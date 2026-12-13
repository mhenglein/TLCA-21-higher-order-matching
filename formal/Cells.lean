import Mould

/-! Ground observations built by cells. The head of a cell is one
    free variable. Its subcomputations enter only through ground holes.
    This implements the cellular grammar of Padovani at the level of
    observations. -/
namespace Matching.Cellular
open Ground Live Saturation

variable {Γ Δ : Ctx} {a b : Ty} {i n k m : Nat} {I J : Type} {q : Bool}

def Small (I : Type) := ∃ l : List I, ∀ j, j ∈ l

theorem noHoles : Small Empty := ⟨[],fun j => nomatch j⟩

theorem Small.sum (s : Small I) (t : Small J) : Small (I ⊕ J) := by
  obtain ⟨l,p⟩ := s
  obtain ⟨r,h⟩ := t
  refine ⟨l.map Sum.inl ++ r.map Sum.inr,?_⟩
  rintro (j|j)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨j,p j,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨j,h j,rfl⟩)

theorem Small.total {J : I → Type} (s : Small I) (t : ∀ j, Small (J j)) : Small (Σ j, J j) := by
  obtain ⟨l,p⟩ := s
  have r := Classical.axiomOfChoice t
  obtain ⟨u,z⟩ := r
  refine ⟨l.flatMap (fun j => (u j).map (Sigma.mk j)),?_⟩
  exact fun ⟨j,v⟩ => List.mem_flatMap.mpr ⟨j,p j,List.mem_map.mpr ⟨v,z j v,rfl⟩⟩

def one (u : D a) : Assignment Bits [a] := raw (add u nil)

def ask (g : Recipe I [a] (.atom i)) (x : D a) (s : I → Bool) : Bool := g s (one x)

theorem chooses {g : Recipe I [a] (.atom i)} (h : Kit i [a] (.atom i) k q g)
    (x : D a) : Selects (ask g x) := by
  apply h.natural constants (fun v => v) (fun _ => one x) coordinates
  intro b j
  cases j with
  | vz => exact x.property.routed constants
  | vs j => cases j

abbrev Signal (Γ : Ctx) := Env Γ → Bool

inductive Gen (i : Nat) (Γ : Ctx) : Signal Γ → Prop
  | dark : Gen i Γ (fun _ => false)
  | node {I : Type} (s : Small I) {a : Ty} (x : Var Γ a)
      {g : Recipe I [a] (.atom i)} (h : Kit i [a] (.atom i) (cap a) true g)
      {u : I → Signal Γ} (children : ∀ j, Gen i Γ (u j)) :
      Gen i Γ (fun e => ask g (e x) (fun j => u j e))

def Room (Γ : Ctx) (n : Nat) := ∀ {a}, Var Γ a → (higher Γ).length + cap a ≤ n

theorem realize {u : Signal Γ} (s : Gen i Γ u) (room : Room Γ n) :
    ∃ t : Tm Γ (.atom i), Long t ∧ narrow n t = true ∧ ∀ e : Env Γ, run t e = u e := by
  induction s with
  | dark => exact ⟨.con 0,.base (.con _),rfl,fun _ => rfl⟩
  | @node I _ a x g h u _ ih =>
    obtain ⟨v,p⟩ := Classical.axiomOfChoice ih
    let ρ : Ren [a] Γ := fun {_} j => match j with
      | .vz => x
      | .vs j => nomatch j
    obtain ⟨t,l,w,r⟩ := h.build ρ v (room x) (fun j => ⟨(p j).1,(p j).2.1⟩)
    refine ⟨t,l,w,fun e => ?_⟩
    have eq : @pull [a] Γ ρ (raw e) = @one a (e x) := by
      funext _ j
      cases j with
      | vz => rfl
      | vs j => cases j
    have m : (fun j => eval off (raw e) (v j)) = (fun j => u j e) :=
      funext (fun j => (p j).2.2 e)
    unfold run
    rw [r,m,eq]
    rfl

abbrev Family (Γ Δ : Ctx) (a : Ty) := Env Γ → Env Δ → V a

/-- The variables in Γ occur only through the ground inputs. -/
def Local (i : Nat) (Γ Δ : Ctx) (a : Ty) (k : Nat) (q : Bool) (t : Family Γ Δ a) :=
  ∃ (I : Type) (_ : Small I) (u : I → Signal Γ) (_ : ∀ j, Gen i Γ (u j))
    (g : Recipe I Δ a), Kit i Δ a k q g ∧ ∀ e d, t e d = g (fun j => u j e) (raw d)

variable {t : Family Γ Δ a}

theorem Local.real (h : Local i Γ Δ a k q t) (e : Env Γ) (d : Env Δ) : Real a (t e d) := by
  obtain ⟨_,_,_,_,_,s,p⟩ := h
  rw [p]
  exact s.real _ _

theorem Local.larger (h : Local i Γ Δ a k q t) (le : k ≤ m) :
    Local i Γ Δ a m q t := by
  obtain ⟨I,s,u,p,g,r,e⟩ := h
  exact ⟨I,s,u,p,g,r.larger le,e⟩

theorem unused (i j k : Nat) (Γ Δ : Ctx) :
    Local i Γ Δ (.atom j) k true (fun _ _ => false) :=
  ⟨Empty,noHoles,(Empty.elim : Empty → Signal Γ),fun v => Empty.elim v,_,Kit.empty _ _ _ _,fun _ _ => rfl⟩

theorem ambient {s : Signal Γ} (h : Gen i Γ s) :
    Local i Γ Δ (.atom i) k true (fun e _ => s e) := by
  refine ⟨Unit,⟨[()],fun _ => List.mem_singleton.mpr rfl⟩,fun _ => s,fun _ => h,
    fun v _ => v (),⟨?_,?_⟩,fun _ _ => rfl⟩
  · intro X R p r d c _
    exact c ()
  · intro Θ ρ u n _ w
    exact ⟨u (), (w ()).1,(w ()).2,fun _ => rfl⟩

theorem Local.ap {f : Family Γ Δ (a ⇒ b)} (p : Local i Γ Δ (a ⇒ b) k false f)
    (h : Local i Γ Δ a k true t) :
    Local i Γ Δ b k false (fun e d => f e d (t e d)) := by
  obtain ⟨I,s,u,c,g,r,z⟩ := p
  obtain ⟨J,w,v,y,l,m,a⟩ := h
  refine ⟨I ⊕ J,s.sum w,Sum.elim u v,?_,_,
    (r.relabel (Sum.inl (β := J))).ap (m.relabel Sum.inr),fun e d => ?_⟩
  · rintro (j|j)
    · exact c j
    · exact y j
  · exact congr (z e d) (a e d)

end Matching.Cellular
