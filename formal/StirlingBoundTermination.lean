import StirlingBoundGame

/-!
Termination for the specialized game, proved without using Theorem 9.11.
A closure is good if each well-behaved list of arguments gives a finite
complete play. Argument types decrease strictly in the definition.
-/
namespace Matching.StirlingBound.Game
noncomputable section

def Ends (p : Position) := ∃ l, Trace p l

theorem advance {p q : Position} (h : q ∈ moves p) (k : Ends q) : Ends p := by
  obtain ⟨l,t⟩ := k
  exact ⟨_,.step h t⟩

theorem end_final (n : Nat) (t : Site) (b : Bool) (θ ξ : Stack) :
    Ends ⟨n,t,.final b,θ,ξ⟩ := ⟨[],.stop trivial⟩

inductive Side where
  | candidate
  | input

def other : Side → Side
  | .candidate => .input
  | .input => .candidate

abbrev Args := Side → List Site → Stack → Prop

/-- A ground input may occur at an old candidate variable still carrying
    children (the ground case following C3). -/
def Good (args : Args) (side : Side) (s : Site) (e : Stack) : Prop :=
  match side with
  | .candidate => ∀ m ls ξ r, args .input ls ξ → Ends ⟨m,s,.args ls r,e,ξ⟩
  | .input => ∀ m t θ r, args .candidate (children t) θ ∨ args .candidate [] θ →
      Ends ⟨m,t,.val s r,θ,e⟩

def inputs : Ty → Args
  | .atom _ => fun _ l _ => l = []
  | .arr a b => fun side l e => ∃ x xs, l = x :: xs ∧
      Good (inputs a) side x e ∧ inputs b side xs e

/-- The variable lookup on either side crosses to a good closure on the
    opposite side. Constant heads just carry their declared type. -/
inductive Resolves (side : Side) (e : Stack) : Name → Ty → Prop where
  | rigid (a : Ty) (i : Nat) : Resolves side e (.con a i) a
  | localVar {a : Ty} {j k : Nat} {s : Site} {u : Stack} :
      e[j]? = some (.save s u k) → Good (inputs a) (other side) s u →
      Resolves side e (.var j) a

def ReadyHead (side : Side) (e : Stack) (s : Site) :=
  ∃ a, Resolves side e (label s) a ∧ inputs a side (children s) e

def Prepared (side : Side) (e : Stack) (s : Site) (a : Ty) :=
  blockWidth s = width a ∧
    ∀ ls u m, inputs a (other side) ls u → ReadyHead side (bind e ls u m) s

theorem single_arg {side : Side} {l : List Site} {e : Stack} (h : inputs (o ⇒ o) side l e) :
    ∃ c, l = [c] ∧ Good (inputs o) side c e := by
  obtain ⟨x,xs,rfl,k,v⟩ := h
  change xs = [] at v
  subst xs
  exact ⟨x,rfl,k⟩

theorem next_child (r : Demand) (w : r.wrapped = true) (s : Site) (k : Site → Position)
    {c : Site} (h : children s = [c]) : k c ∈ descend r s k := by
  rcases r with ⟨b,v⟩
  change b = true at w
  subst b
  rw [descend,h,directions,goal_shape]
  exact List.mem_singleton_self _

theorem gameB (m : Nat) (t : Site) (r : Demand) (θ ξ : Stack) (w : r.wrapped = true)
    (args : inputs (o ⇒ o) .candidate (children t) θ) : Ends ⟨m,t,.empty r,θ,ξ⟩ := by
  obtain ⟨c,h,k⟩ := single_arg args
  apply advance (q := ⟨m+1,c,.args [] ⟨false,r.bit⟩,θ,ξ⟩)
  · change _ ∈ moveB m t r θ ξ
    rw [moveB,ite_eq_left w]
    exact next_child r w t (fun s => ⟨m+1,s,.args [] ⟨false,r.bit⟩,θ,ξ⟩) h
  · exact k _ _ _ _ rfl

theorem gameA (m : Nat) (t : Site) (ls : List Site) (r : Demand) (θ ξ : Stack)
    (h : ReadyHead .candidate (bind θ ls ξ m) t) : Ends ⟨m,t,.args ls r,θ,ξ⟩ := by
  obtain ⟨a,z,args⟩ := h
  generalize eq : label t = name at z
  cases z with
  | @localVar a j k s u get good =>
    apply advance (q := ⟨m+1,t,.val s r,bind θ ls ξ m,u⟩)
    · change _ ∈ moveA m t ls r θ ξ
      simp [moveA,eq,get]
    · exact good _ _ _ _ (.inl args)
  | rigid a i =>
    let q := if a = o then State.final (!r.wrapped && decide (i = r.bit.toNat))
      else if r.wrapped && decide (a = (o ⇒ o)) && decide (i = 2)
        then State.empty r else State.final false
    apply advance (q := ⟨m+1,t,q,bind θ ls ξ m,ξ⟩)
    · change _ ∈ moveA m t ls r θ ξ
      rw [moveA]; simp only [eq]; exact List.mem_singleton_self _
    · unfold q
      split
      · exact end_final _ _ _ _ _
      · split
        · next j =>
          simp only [Bool.and_eq_true,decide_eq_true_eq] at j
          rw [j.1.2] at args
          exact gameB _ _ _ _ _ j.1.1 args
        · exact end_final _ _ _ _ _

theorem gameC (m : Nat) (t l : Site) (r : Demand) (θ ξ : Stack)
    (h : ReadyHead .input (bind ξ (actuals l t) θ m) l) :
    Ends ⟨m,t,.val l r,θ,ξ⟩ := by
  let ξ' := bind ξ (actuals l t) θ m
  obtain ⟨a,z,args⟩ := h
  generalize eq : label l = name at z
  cases z with
  | @localVar a j k s u get good =>
    apply advance (q := ⟨m+1,s,.args (children l) r,u,ξ'⟩)
    · change _ ∈ moveC m t l r θ ξ
      simp [moveC,eq,get,ξ']
    · exact good _ _ _ _ args
  | rigid a i =>
    by_cases b : a = o
    · apply advance (q := ⟨m+1,t,.final (!r.wrapped && decide (i = r.bit.toNat)),θ,ξ'⟩)
      · change _ ∈ moveC m t l r θ ξ
        simp [moveC,eq,b,ξ']
      · exact end_final _ _ _ _ _
    · by_cases j : (r.wrapped && decide (a = (o ⇒ o)) && decide (i = 2)) = true
      · have z := j
        simp only [Bool.and_eq_true,decide_eq_true_eq] at z
        rw [z.1.2] at args
        obtain ⟨c,h,k⟩ := single_arg args
        apply advance (q := ⟨m+1,t,.val c ⟨false,r.bit⟩,θ,ξ'⟩)
        · change _ ∈ moveC m t l r θ ξ
          rw [moveC]; simp only [eq,ite_eq_right b,ite_eq_left j]
          exact next_child r z.1.1 l (fun s => ⟨m+1,t,.val s ⟨false,r.bit⟩,θ,ξ'⟩) h
        · exact k _ _ _ _ (.inr rfl)
      · apply advance (q := ⟨m+1,t,.final false,θ,ξ'⟩)
        · change _ ∈ moveC m t l r θ ξ
          rw [moveC]; simp only [eq,ite_eq_right b,ite_eq_right j]
          exact List.mem_singleton_self _
        · exact end_final _ _ _ _ _

theorem prepared_good {side : Side} {s : Site} {e : Stack} {a : Ty}
    (h : Prepared side e s a) : Good (inputs a) side s e := by
  cases side with
  | candidate => exact fun m ls ξ r k => gameA _ _ _ _ _ _ (h.2 ls ξ m k)
  | input =>
    intro m t θ r k
    apply gameC
    apply h.2
    rw [actuals,h.1]
    cases a with
    | atom => rfl
    | arr a b =>
      rw [ite_eq_right (by simp [width])]
      rcases k with k | ⟨x,xs,bad,_⟩
      · exact k
      · cases bad


variable {Γ : Ctx} {a b : Ty} {side : Side} {e : Stack}

def Context (side : Side) (e : Stack) (Γ : Ctx) :=
  ∀ {a} (i : Var Γ a), Resolves side e (.var (depthIndex i)) a

theorem add_entry (h : Context side e Γ) {s : Site} {u : Stack} (m : Nat)
    (k : Good (inputs a) (other side) s u) :
    Context side (.save s u m :: e) (a :: Γ) := by
  intro b i
  cases i with
  | vz => exact .localVar rfl k
  | vs i =>
    cases h i with
    | localVar get ok => exact .localVar (by rw [depthIndex,List.getElem?_cons_succ]; exact get) ok

def atPath (t : Tm Γ a) (path : List Nat) : Site := ⟨path,arena t⟩

def SpineOK (side : Side) (e : Stack) (s : Site) (a : Ty) :=
  blockWidth s = 0 ∧ ∃ b, Resolves side e (label s) b ∧
    ∀ extra, inputs a side extra e → inputs b side (children s ++ extra) e

theorem base_ready {i : Nat} {s : Site} (h : SpineOK side e s (.atom i)) :
    Prepared side e s (.atom i) := by
  obtain ⟨z,b,k,p⟩ := h
  refine ⟨z,?_⟩
  intro ls u m args
  change ls = [] at args
  subst ls
  have q := p [] rfl
  rw [List.append_nil] at q
  exact ⟨b,k,q⟩

theorem syntax_width (t : Tm Γ a) (path : List Nat) :
    (Long t → blockWidth (atPath t path) = width a) ∧
    (Head t → blockWidth (atPath t path) = 0) := by
  induction t with
  | var | con => constructor <;> intro h <;> cases h <;> rfl
  | lam t ih =>
    constructor
    · intro h
      cases h with
      | lam l =>
        have z := ih.1 l
        simp only [atPath,arena] at z ⊢
        generalize arena t = n at z ⊢
        cases n
        exact congrArg Nat.succ z
    · intro h; cases h
  | app f u ih _ =>
    have z (h : Head (.app f u)) : blockWidth (atPath (.app f u) path) = 0 := by
      cases h with
      | app hf _ =>
        have r := ih.2 hf
        simp only [atPath,arena] at r ⊢
        generalize arena f = n at r ⊢
        cases n; exact r
    refine ⟨?_,z⟩
    intro l; cases l with
    | base h => exact z h

theorem lambda_ready {t : Tm (a :: Γ) b} {path : List Nat}
    (ctx : Context side e Γ) (l : Long t)
    (ih : ∀ e', Context side e' (a :: Γ) → Prepared side e' (atPath t path) b) :
    Prepared side e (atPath (.lam t) path) (a ⇒ b) := by
  -- Width under a lambda follows from long syntax. It cannot depend
  -- on there being a good argument available in the current environment.
  have shape : ∃ n h cs, arena t = .mk n h cs := by cases arena t; exact ⟨_,_,_,rfl⟩
  obtain ⟨n,h,cs,tree⟩ := shape
  constructor
  · exact (syntax_width _ path).1 (.lam l)
  · intro ls u m args
    obtain ⟨x,xs,rfl,g,k⟩ := args
    have z := (ih _ (add_entry ctx m g)).2 xs u m k
    have eq : bind e (x :: xs) u m = bind (.save x u m :: e) xs u m := by
      simp [bind]
    rw [eq]
    simp only [atPath,arena,tree,ReadyHead,label,children] at z ⊢
    exact z

theorem app_sites (f : Tm Γ (a ⇒ b)) (u : Tm Γ a) (path : List Nat) :
    ∃ target, children (atPath (.app f u) path) =
      children (atPath f path) ++ [atPath u target] := by
  simp only [atPath,arena]
  cases arena f with
  | mk n x cs =>
    refine ⟨path ++ [cs.length+1],?_⟩
    simp [children,List.zipIdx_append]

theorem spine_app {f : Tm Γ (a ⇒ b)} {u : Tm Γ a} {path : List Nat}
    (h : SpineOK side e (atPath f path) (a ⇒ b))
    (k : ∀ target, Prepared side e (atPath u target) a) :
    SpineOK side e (atPath (.app f u) path) b := by
  obtain ⟨z,c,p,q⟩ := h
  have eq : label (atPath (.app f u) path) = label (atPath f path) := by
    simp only [atPath,arena]; cases arena f; rfl
  refine ⟨?_,c,eq.symm ▸ p,?_⟩
  · simp only [atPath,arena] at z ⊢; generalize arena f = n at z ⊢; cases n; exact z
  · intro extra v
    obtain ⟨j,r⟩ := app_sites f u path
    rw [r,List.append_assoc]
    exact q _ ⟨_,_,rfl,prepared_good (k j),v⟩


theorem typed (t : Tm Γ a) (path : List Nat) (ctx : Context side e Γ) :
    (Long t → Prepared side e (atPath t path) a) ∧
    (Head t → SpineOK side e (atPath t path) a) := by
  induction t generalizing e path with
  | var i =>
    have k : SpineOK side e (atPath (.var i) path) _ :=
      ⟨rfl,_,ctx i,fun _ h => h⟩
    refine ⟨?_,fun _ => k⟩
    intro l; cases l; exact base_ready k
  | con i =>
    constructor
    · intro l; cases l
      exact base_ready ⟨rfl,_,.rigid _ i,fun _ h => h⟩
    · exact fun _ => ⟨rfl,_,.rigid _ i,fun _ h => h⟩
  | lam t ih =>
    constructor
    · intro l; cases l with
      | lam h => exact lambda_ready ctx h (fun _ k => (ih path k).1 h)
    · intro h; cases h
  | @app Γ a b f u hf hu =>
    have k (h : Head (.app f u)) : SpineOK side e (atPath (.app f u) path) b := by
      cases h with
      | app g l => exact spine_app ((hf path ctx).2 g) (fun j => (hu j ctx).1 l)
    refine ⟨?_,k⟩
    intro l; cases l with
    | base h => exact base_ready (k h)

theorem closed_good (side : Side) (t : Tm [] a) (l : Long t) :
    Good (inputs a) side (root (arena t)) [] :=
  prepared_good ((typed t [] (side := side) (e := []) (by intro _ i; cases i)).1 l)

variable {I : Type} {A : Ty}

theorem finite_play (p : Experiment I A) (H : I → Bool) (t : Tm [] (X A))
    (l : Long t) (b : Bool) : Ends (initial p H t b) := by
  let u := test p (if b then changed H else star)
  have good : Good (inputs (Y A)) .input (root (arena u)) [] :=
    closed_good _ u (test_long _ _)
  exact closed_good .candidate t l 1 [root (arena u)] [] ⟨p.wrap,b⟩ ⟨_,[],rfl,good,rfl⟩

theorem complete_one (p : Position) (h : Ends p) : (complete p).length = 1 := by
  unfold Ends at h
  rw [complete,dite_eq_left h]; rfl

theorem play_count (p : Experiment I A) (H : I → Bool) (t : Tm [] (X A))
    (l : Long t) : (plays p H t).length = 2 := by
  rw [plays,List.length_append,complete_one _ (finite_play p H t l false),
    complete_one _ (finite_play p H t l true)]

end
end Matching.StirlingBound.Game
