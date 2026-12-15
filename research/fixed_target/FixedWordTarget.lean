import FixedWordCall

/-! # Putting a J test into a closed argument of arbitrary type

Postcompose that argument by the function under test. Apply it to
constant inputs that force a fresh pin. Inspect the result at its parent.
All arguments before this one may be ignored. -/
namespace Matching.Fixed.Functional.Child

open Adversary
open Adversary.Powers (Counts Model dark nil)
open Scan (O D One)
open Interpolation (domains)
variable {Γ Δ : Ctx} {S T : Ty}

def post : (a : Ty) → One a → {Γ : Ctx} → Tm Γ D → Tm Γ a → Tm Γ a
  | .atom 0, _, _, f, x => .app f x
  | .atom (i+1), p, _, _, _ => False.elim (Nat.succ_ne_zero i p)
  | .arr _ b, p, _, f, x => .lam (post b p.2 (ren shift f) (.app (ren shift x) (.var .vz)))

theorem pure_post (s : One S) (f : Tm Γ D) (x : Tm Γ S) (p : Uses [] f) (q : Uses [] x) :
    Uses [] (post S s f x) := by
  induction S generalizing Γ with
  | atom i =>
    have e : i = 0 := s
    subst i
    exact ⟨p,q⟩
  | arr _ _ _ ih =>
    exact ⟨s.1,ih _ _ _ ((uses_ren _ _ _).mpr p) ⟨(uses_ren _ _ _).mpr q,s.1⟩⟩

theorem post_id {B : Nat → Type} (s : One S) (f : Tm Γ D) (x : Tm Γ S)
    (K : Constants B) (e : Assignment B Γ) (h : eval K e f = id) :
    eval K e (post S s f x) = eval K e x := by
  induction S generalizing Γ with
  | atom i =>
    have g : i = 0 := s
    subst i
    change eval K e f (eval K e x) = _
    rw [h]; rfl
  | arr a b _ ih =>
    funext y
    have z := ih s.2 (ren shift f) (.app (ren shift x) (.var .vz)) (extend y e)
      (by rw [eval_ren]; exact h)
    rw [eval,eval_ren] at z
    exact z

def supply : (a : Ty) → Model a → V
  | .atom _, v => v
  | .arr a b, f => supply b (f (hold a pin))

theorem supply_post (s : One S) (f : Tm Γ D) (x : Tm Γ S) (e : Assignment Counts Γ) :
    supply S (eval dark e (post S s f x)) = eval dark e f (supply S (eval dark e x)) := by
  induction S generalizing Γ with
  | atom i =>
    have g : i = 0 := s
    subst i
    rfl
  | arr a b _ ih =>
    have z := ih s.2 (ren shift f) (.app (ren shift x) (.var .vz))
      (@extend Γ a Counts (hold a pin) e)
    rw [eval_ren,eval,eval_ren] at z
    exact z

def Keeps : (a : Ty) → Model a → Prop
  | .atom _, v => v = pin
  | .arr a b, f => ∀ v, Keeps a v → Keeps b (f v)

theorem hold_keeps (a : Ty) : Keeps a (hold a pin) := by
  induction a with
  | atom => rfl
  | arr _ _ _ ih => exact fun _ _ => ih

theorem supply_pin (a : Ty) (v : Model a) (p : Keeps a v) : supply a v = pin := by
  induction a with
  | atom => exact p
  | arr _ _ _ ih => exact ih _ (p _ (hold_keeps _))

theorem keep_term (t : Tm Γ S) (p : Uses [] t) (e : Assignment Counts Γ)
    (h : ∀ {a} (i : Var Γ a), Keeps a (e i)) : Keeps S (eval dark e t) := by
  induction t with
  | var i => exact h i
  | con => cases p.2
  | app _ _ l r => exact l p.1 e h _ (r p.2 e h)
  | lam _ ih =>
    intro v w
    apply ih p.2 (extend v e)
    intro _ i
    cases i with
    | vz => exact w
    | vs i => exact h i

theorem force_pin (x : Tm Γ S) (p : Uses [] x)
    (q : independent Γ.length (code x) = true) (e : Assignment Counts Γ) :
    supply S (eval dark e x) = pin := by
  obtain ⟨u,rfl⟩ := lift_unused x (independent_skips _ q 0) (Numeral.keep (Γ := Γ)) (by
    intro _ j h
    exact False.elim (Nat.not_le.mpr j.lt (h.resolve_left (Nat.not_lt_zero _))))
  rw [eval_ren]
  exact supply_pin _ _ (keep_term _ ((uses_ren _ _ _).mp p) _ (fun i => nomatch i))

def probe (f : Tm Γ (T ⇒ O)) (x : Tm Γ T) (a : One T) : Tm Γ H :=
  .lam (.app (ren shift f) (post T a (.var .vz) (ren shift x)))

theorem probe_pure (f : Tm Γ (T ⇒ O)) (x : Tm Γ T)
    (p : Uses [] f) (q : Uses [] x) : Uses [] (probe f x (use_type q)) :=
  ⟨unary_ok,(uses_ren _ _ _).mpr p,pure_post _ _ _ unary_ok ((uses_ren _ _ _).mpr q)⟩

def lamp (y : V) : V := if y = pin then green else some 2

theorem detector (f : Tm Γ (T ⇒ O)) (x : Tm Γ T)
    (p : Uses [] f) (q : Uses [] x) (h : Head f) (k : independent Γ.length (code x) = true) :
    ∃ (e : Assignment Counts Γ), eval dark e (.app f x) = green ∧
      Hides (eval dark e (probe f x (use_type q))) ∧ Detects (eval dark e (probe f x (use_type q))) := by
  let see : Model (T ⇒ Scan.O) := fun v => lamp (supply T v)
  have finite : Finite (T ⇒ Scan.O) see := by
    intro v _
    dsimp only [see,lamp]
    split
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨e,_,c⟩ := set_head f p h see finite
  have b := force_pin x q k e
  have y (g : Model D) : eval dark e (probe f x (use_type q)) g = lamp (g pin) := by
    let z := @extend Γ D Counts g e
    change eval dark z (ren shift f) (eval dark z (post T (use_type q) (.var .vz) (ren shift x))) = _
    rw [eval_ren]
    change eval dark e f (eval dark z (post T (use_type q) (.var .vz) (ren shift x))) = _
    erw [c]
    unfold see
    rw [supply_post,eval_ren]
    change lamp (g (supply T (eval dark e x))) = _
    rw [b]
  refine ⟨e,?_,?_,?_⟩
  · erw [eval,c]
    unfold see
    rw [b]
    rfl
  · intro g
    rw [y]
    unfold lamp
    split <;> intro z <;> cases z
  · intro g a
    rw [y] at a
    unfold lamp at a
    split at a
    · exact ⟨pin,by assumption⟩
    · cases a


theorem test_body (f : Tm Γ (T ⇒ O)) (x : Tm Γ T)
    (p : Uses [] f) (q : Uses [] x) (h : Head f) (k : independent Γ.length (code x) = true)
    (t : Tm [] P) :
    Conv (.app (sub empty t) (probe f x (use_type q))) (.app f x) ↔ Conv t J := by
  constructor
  · intro c
    obtain ⟨e,b,a,d⟩ := detector f x p q h k
    apply recognize t a d
    have u := c.semantic dark e
    erw [eval,Marker.closed dark e t nil,b] at u
    exact u
  · intro c
    apply by_eval
    intro e
    erw [eval,Marker.closed rigid e t reflectVars,c.semantic rigid]
    let z := @extend Γ D Tree id e
    change eval rigid z (ren shift f)
      (eval rigid z (post T (use_type q) (.var .vz) (ren shift x))) = _
    rw [eval_ren,post_id _ _ _ _ _ rfl,eval_ren]
    rfl

def prepare (f : Tm Γ H) : Tm [] (P ⇒ domains Γ O) :=
  .lam (wrap Γ (.app (.var (right Γ .vz)) (ren (left [P]) f)))

theorem prepare_pure (m : Context Γ) {f : Tm Γ H} (p : Uses [] f) : Uses [] (prepare f) := by
  have a : One P := ⟨⟨unary_ok,atom_ok⟩,atom_ok⟩
  exact ⟨a,wrap_uses m _ ⟨a,(uses_ren _ _ _).mpr p⟩⟩

theorem placed (f : Tm Γ H) (t : Tm Δ P) :
    Conv (.app (sub empty (prepare f)) t) (wrap Γ (.app (ren (right Γ) t) (ren (left Δ) f))) := by
  apply (Conv.beta _ _).trans
  rw [sub_sub]
  have h : (fun {a} (i : Var [P] a) => sub (Matching.single t) (slift empty i)) =
      @push [] Δ P t empty := by
    funext _ i
    cases i with
    | vz => rfl
    | vs i => cases i
  rw [h]
  erw [wrap_sub,sub,sub,under_right,sub_ren]
  have k : (fun {a} (j : Var Γ a) => under Γ (push t empty) (left [P] j)) =
      @Live.asSub Γ (Γ ++ Δ) (left Δ) := funext fun _ => funext (under_left _)
  erw [k,Live.as_ren]
  exact .refl _

theorem place_closed (f : Tm Γ H) (t : Tm [] P) :
    Conv (.app (prepare f) t) (Interpolation.close (.app (sub empty t) f)) := by
  have e := placed f t
  rw [empty_unique empty vars,sub_id] at e
  rw [← wrapEmpty_close]
  unfold wrapEmpty
  erw [ren,ren_sub]
  have h := empty_unique (fun i => ren (left []) (empty i)) (Live.asSub (right Γ))
  erw [h,Live.as_ren]
  exact e


theorem substitute_outer (f : Tm Γ H) (v : Tm [H] (Ask T)) :
    Conv (.app (ren (right Γ) (outer v)) (ren (left [Judge T]) f))
      (.app (.var (right Γ .vz)) (ren (left [Judge T]) (sub (push f empty) v))) := by
  apply by_eval
  intro e
  let l : Assignment Tree Γ := fun i => e (left [Judge T] i)
  let w := eval rigid l f
  let z : Assignment Tree [Judge T] := fun i => e (right Γ i)
  let a := @extend [Judge T] H Tree w z
  have h : (fun {s} (i : Var [H] s) => a (rlift shift i)) =
      (fun {s} (i : Var [H] s) => eval rigid l (push f empty i)) := by
    funext _ i
    cases i with
    | vz => rfl
    | vs i => cases i
  erw [eval,eval_ren,eval_ren,eval,eval_ren,eval_sub]
  change e (right Γ .vz) (eval rigid a (ren (rlift shift) v)) = _
  erw [eval_ren,h]
  rfl

theorem prepared_count (f : Tm Γ H) (v : Tm [H] (Ask T)) :
    let l := Tm.app (sub empty (prepare f)) (outer v)
    Marker.calls (code l) = 1 ∧ Marker.calls (nf l) = 1 := by
  constructor
  · have a := Marker.before (prepare f) (Numeral.keep (Γ := [Judge T]))
      (fun i => nomatch i) (Nat.succ_pos _)
    rw [← Live.as_ren,empty_unique (Live.asSub Numeral.keep) empty] at a
    exact (congr (congrArg Nat.add a) (single v).1).trans rfl
  · erw [(placed f (outer v)).same_nf,wrap_count,(substitute_outer f v).same_nf]
    let arg := sub (push f empty) v
    have d : 0 < (Γ ++ [Judge T]).length := by simp
    have c := Marker.after_readback arg (left [Judge T]) (fun j => raised j) d
    change (if (right (Γ := [Judge T]) Γ (.vz : Var [Judge T] (Judge T))).level = 0
      then 1 else 0) + Marker.calls (nf (ren (left [Judge T]) arg)) = 1
    rw [root,c]
    rfl

structure Gate (u : Tm [] S) where
  hole : Tm [] (P ⇒ S)
  pure : Uses [] hole
  exactTest : ∀ t : Tm [] P, Conv (.app hole t) u ↔ Conv t J
  count : ∀ {A} (v : Tm [H] (Ask A)),
    let l := Tm.app (sub empty hole) (outer v)
    Marker.calls (code l) = 1 ∧ Marker.calls (nf l) = 1

def Gate.move {u v : Tm [] S} (a : Gate u) (h : Conv u v) : Gate v where
  hole := a.hole
  pure := a.pure
  exactTest t := Iff.trans ⟨fun p => p.trans h.symm,fun p => p.trans h⟩ (a.exactTest t)
  count := a.count

def gate (f : Tm Γ (T ⇒ O)) (x : Tm Γ T)
    (p : Uses [] f) (q : Uses [] x) (h : Head f) (k : independent Γ.length (code x) = true)
    (m : Context Γ) : Gate (Interpolation.close (.app f x)) where
  hole := prepare (probe f x (use_type q))
  pure := prepare_pure m (probe_pure f x p q)
  exactTest t := by
    have c := place_closed (probe f x (use_type q)) t
    exact Iff.trans ⟨fun b => c.symm.trans b,fun b => c.trans b⟩
      (close_eq.trans (test_body f x p q h k t))
  count := prepared_count _


theorem find_gate (v : Tm Γ S) (p : Uses [] v) (l : Long v) (m : Context Γ)
    (a : localArgs Γ.length (code v) = true) (b : Cellular.terminal (code v) = false) :
    Nonempty (Gate (Interpolation.close v)) := by
  induction v with
  | var => cases b
  | con => cases p.2
  | lam _ ih =>
    cases l with
    | lam u =>
      refine ih p.2 u ?_ a b
      intro _ i
      cases i with
      | vz => exact p.1
      | vs i => exact m i
  | app f x _ _ =>
    cases l with
    | @base _ i _ k =>
      have e : i = 0 := use_type p
      subst i
      cases k with
      | app h _ =>
        exact ⟨gate f x p.1 p.2 h ((Bool.and_eq_true _ _).mp a).2 m⟩

theorem closed_child (u : Tm [] S) (p : Uses [] u) (a : localArgs 0 (nf u) = true)
    (b : Cellular.terminal (nf u) = false) : Nonempty (Gate u) := by
  obtain ⟨v,c,l,r⟩ := normal_exists u
  have h := plain_nf u p
  rw [← r] at h a b
  obtain ⟨g⟩ := find_gate v (plain_code v (use_type p) h) l (fun i => nomatch i) a b
  exact ⟨g.move c.symm⟩

/-- Trichotomy of proof methods. The third case is a reduction
from the single fixed target J, with no source theorem assumed. -/
theorem cases_of_target (u : Tm [] S) (p : Uses [] u) :
    (Cellular.terminal (nf u) = true ∧ Easy u) ∨
    (localArgs 0 (nf u) = false ∧ Hard (Restricted u 5) ∧ Hard (Single u)) ∨
    (Cellular.terminal (nf u) = false ∧ localArgs 0 (nf u) = true ∧ Nonempty (Gate u)) := by
  cases h : Cellular.terminal (nf u) with
  | true => exact .inl ⟨rfl,easy h⟩
  | false =>
    cases l : localArgs 0 (nf u) with
    | false => exact .inr (.inl ⟨rfl,hard_edge p l⟩)
    | true => exact .inr (.inr ⟨rfl,rfl,closed_child u p l h⟩)


variable {u : Tm [] S}

def Gate.problem (g : Gate u) (t : Tm [T] P) : Problem :=
  ⟨[T],S,.app (sub empty g.hole) t,u⟩

theorem Gate.solves (g : Gate u) (t : Tm [T] P) (σ : Sub [T] []) :
    Solves (g.problem t) σ ↔ Conv (sub σ t) J := by
  change Conv (sub σ (.app (sub empty g.hole) t)) u ↔ _
  rw [sub,weaken_close]
  exact g.exactTest _

theorem Gate.solvable (g : Gate u) (t : Tm [T] P) :
    Solvable (g.problem t) ↔ Solvable ⟨[T],P,t,J⟩ :=
  exists_congr (fun σ => g.solves _ σ)

theorem Gate.pure_witness (g : Gate u) (t : Tm [T] P) (h : PureSolution ⟨[T],P,t,J⟩) :
    PureSolution (g.problem t) := by
  obtain ⟨σ,p,k⟩ := h
  exact ⟨σ,(g.solves _ _).mpr p,k⟩

def OnceAt (u : Tm [] S) (n : Nat) (r : Problem) :=
  Restricted u n r ∧ Marker.calls (code r.lhs) = 1 ∧ Marker.calls (nf r.lhs) = 1

theorem order_judge (a : Ty) : (Judge a).order = a.order + 2 := by
  simp only [Ty.order]
  omega

theorem Gate.order (g : Gate u) (m : Uses [] u) (t : Tm [T] P) (p : Uses [] t) (h : One T) :
    Restricted u T.order (g.problem t) ∧
    OnceAt u (T.order+2) (g.problem (outer (argument t))) := by
  have a : One (Judge T) := ⟨⟨h,atom_ok⟩,atom_ok⟩
  exact ⟨⟨⟨_,rfl,h,rfl⟩,rfl,HEq.rfl,⟨uses_weaken g.pure,p⟩,m⟩,
    ⟨⟨_,rfl,a,order_judge _⟩,rfl,HEq.rfl,⟨uses_weaken g.pure,(pure_task h p).1⟩,m⟩,
    g.count (argument t)⟩

open Scan (ty term)
open HOM.PCP (Input Solution)
open HOM.Computability (Effective eff_const eff_congr)
open HOM.Computability.Printing (bitsCode emit emit_node eff_node eff_app)
open HOM.Computability.Alphabet (inputCode)

theorem Gate.print (a : Gate u) {B : Input → Ty} (t : ∀ p : Input, Tm [B p] P)
    (b : Effective inputCode bitsCode (fun p => emit (ty (B p))))
    (l : Effective inputCode bitsCode (fun p => emit (term (t p)))) :
    Effective inputCode bitsCode (fun p => Scan.bits (a.problem (t p))) := by
  have ctx := eff_node b (eff_const _ _ (emit (.leaf 0)))
  have v := eff_app (eff_const _ _ (emit (term a.hole))) l
  have body := eff_node v (eff_const _ _ (emit (term u)))
  apply eff_congr (eff_node ctx (eff_node (eff_const _ _ (emit (ty S))) body))
  intro p
  simp only [Scan.bits,Scan.shape,problem,Scan.context,emit_node,Print.put_app,Scan.shift_code]

theorem Gate.print_once (a : Gate u) {B : Input → Ty} (t : ∀ p : Input, Tm [B p] P)
    (b : Effective inputCode bitsCode (fun p => emit (ty (B p))))
    (l : Effective inputCode bitsCode (fun p => emit (term (t p)))) :
    Effective inputCode bitsCode
      (fun p => Scan.bits (a.problem (outer (argument (t p))))) := by
  apply a.print
  · have o := eff_const inputCode bitsCode (emit (ty Scan.O))
    apply eff_congr (eff_node (eff_node b o) o)
    intro p
    simp only [ty,emit_node]
  · have v := eff_const inputCode bitsCode (emit (HOM.BinarySyntax.termShape (.var 1)))
    apply eff_congr (Print.eff_bind (eff_const _ _ (emit (ty H)))
      (eff_app v (Print.eff_bind b (eff_app l v))))
    intro p
    have c : term (ren (rlift shift) (argument (t p)) (Δ := [H,Judge (B p)])) =
        term (argument (t p)) := by
      apply Scan.ren_code
      intro _ i
      cases i with
      | vz => rfl
      | vs i => cases i
    have d : term (ren (rlift (Numeral.keep (Γ := [H]))) (t p)) = term (t p) := by
      apply Scan.ren_code
      intro _ i
      cases i with
      | vz => rfl
      | vs i => cases i
    symm
    erw [outer,Print.put_lam,Print.put_app,c,argument,Print.put_lam,Print.put_app,d]
    rfl


/-- The source is an explicit hypothesis. Both the syntax map and
the correctness proof of the J reduction are required. -/
theorem Gate.transfer (g : Gate u) (p : Uses [] u) {n : Nat} {B : Input → Ty}
    (t : ∀ i : Input, Tm [B i] P)
    (b : Effective inputCode bitsCode (fun i => emit (ty (B i))))
    (l : Effective inputCode bitsCode (fun i => emit (term (t i))))
    (valid : ∀ i, One (B i) ∧ (B i).order = n ∧ Uses [] (t i))
    (correct : ∀ i, Solution i ↔ Solvable ⟨[B i],P,t i,J⟩)
    (pure : ∀ i, Solution i → PureSolution ⟨[B i],P,t i,J⟩) :
    Hard (Restricted u n) ∧ Hard (OnceAt u (n+2)) := by
  constructor
  · refine ⟨fun i => g.problem (t i),g.print t b l,?_⟩
    intro i
    obtain ⟨a,h,k⟩ := valid i
    exact ⟨h ▸ (g.order p _ k a).1,(correct i).trans (g.solvable _).symm,
      fun w => g.pure_witness _ (pure i w)⟩
  · refine ⟨fun i => g.problem (outer (argument (t i))),g.print_once t b l,?_⟩
    intro i
    obtain ⟨a,h,k⟩ := valid i
    exact ⟨h ▸ (g.order p _ k a).2,
      (correct i).trans ((one_call _).symm.trans (g.solvable _).symm),
      fun w => g.pure_witness _ (Child.pure_witness a (pure i w))⟩

/-- A closed argument may itself use functions of any order. -/
def deep : Tm [] ((P ⇒ O) ⇒ O) :=
  .lam (.app (.var .vz) (.lam (.app (.var .vz) (.lam (.var .vz)))))

theorem deeply_nested : Nonempty (Gate deep) :=
  closed_child _ (by simp [deep,P,H,Uses,Scan.One,D,Scan.O]) rfl rfl

end Matching.Fixed.Functional.Child
