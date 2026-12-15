import BlockSpace
import Visibility

/-! Choose independent positions by a logical relation on one block.
A coordinate may contain a passive value of any type. -/
namespace Matching.Block

open Rows CallSource Visibility

variable {F : Frame} {K : Sig} {U : Ctx} {a b : Ty}
  {n m p k d : Nat} {h : 2 ≤ d} {S : Space F K h U m p n} {g : Fin m}

abbrev Forest (n : Nat) := Fin n → Frame.PartialCode

def Same (S : Space F K h U m p n) (J : List (Fin p)) (i l : Fin n) :=
  ∀ j ∈ J, ∀ t, S.get t j i = S.get t j l

def Limited (S : Space F K h U m p n) (g : Fin m) (s : Forest n) :=
  ∀ z i, S.label i = g → ∀ c, s i z = some c →
    ∃ J : List (Fin p), J.length ≤ heads c ∧
      ∀ u v, S.label u = g → S.label v = g → Same S J u v → s u z = s v z

theorem limited_const (S : Space F K h U m p n) (g : Fin m) (s : Frame.PartialCode) :
    Limited S g (fun _ => s) := fun _ _ _ _ _ => ⟨[],Nat.zero_le _,fun _ _ _ _ _ => rfl⟩

theorem limited_app {s w : Forest n} (r : Limited S g s) (u : Limited S g w) (a : Ty) :
    Limited S g (fun i z => Frame.combine a (s i z) (w i z)) := by
  intro z i l c e
  dsimp only at e
  cases hf : s i z with
  | none => rw [hf] at e; cases e
  | some f =>
    cases hx : w i z with
    | none => rw [hf,hx] at e; cases e
    | some x =>
      rw [hf,hx] at e
      cases e
      obtain ⟨J,j,t⟩ := r z i l f hf
      obtain ⟨L,k,y⟩ := u z i l x hx
      refine ⟨J ++ L,by rw [List.length_append,heads]; exact Nat.add_le_add j k,?_⟩
      intro v w hv hw same
      dsimp only
      rw [t v w hv hw (fun a e => same a (List.mem_append_left _ e)),
          y v w hv hw (fun a e => same a (List.mem_append_right _ e))]

theorem limited_clip {s : Forest n} (r : Limited S g s) :
    Limited S g (fun i => F.read (F.clip (s i))) := by
  intro z i l c m
  obtain ⟨J,b,u⟩ := r z i l c ((F.clipped _ _ _).mp m).2.1
  refine ⟨J,b,?_⟩
  intro x y hx hy q
  have eq := u x y hx hy q
  simp only [Frame.read,Frame.clip,eq]

theorem limited_lam {s : Forest n} (r : Limited S g s) :
    Limited S g (fun i z => (s i (z+1)).map Code.lam) := by
  intro z i l c e
  obtain ⟨b,w,rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨J,k,u⟩ := r (z+1) i l b w
  exact ⟨J,k,fun x y hx hy q => congrArg (Option.map Code.lam) (u x y hx hy q)⟩

def system (S : Space F K h U m p n) (g : Fin m) (l : n ≤ k) : System F.Base k where
  Obj := Unit
  n _ := n
  small _ := l
  step _ _ r := r = id
  refl _ := rfl
  trans := by intros; subst_vars; rfl
  ground _ _ v := Limited S g (fun i => F.read (v i))
  pull := by intro _ _ r _ _ e z; change r = id at e; subst r; exact z

variable {l : n ≤ k}

theorem reflect (S : Space F K h U m p n) (g : Fin m) (l : n ≤ k) (a : Ty) :
    (∀ v, Lift (system S g l) a () v →
      Limited S g (fun i => (F.view a).down (v i))) ∧
    (∀ s, Limited S g s →
      Lift (system S g l) a () (fun i => (F.view a).up (s i))) := by
  induction a with
  | atom => exact ⟨fun _ z => z,fun _ z => limited_clip z⟩
  | arr a b ia ib =>
    constructor
    · intro v hv z i hi c e
      have t := ia.2 _ (limited_const S g (fun _ => some (.var z)))
      exact limited_lam (ib.1 _ (invoke hv t)) z i hi c e
    · intro s z
      intro t r e x hx
      change r = id at e
      subst r
      exact ib.2 _ (limited_app z (ia.1 x hx) a)

theorem respects (S : Space F K h U m p n) (g : Fin m) (l : n ≤ k) :
    Respects (system S g l) K F.interp := by
  intro a i _ _
  exact (reflect S g l a).2 _ (limited_const S g (fun _ => some (.con i)))

theorem constant {x : F.Value a} (u : Inside F K h a x)
    (S : Space F K h U m p n) (g : Fin m) (l : n ≤ d) :
    Lift (system S g l) a () (fun _ => x) :=
  at_system u _ (respects S g l)
    (fun t z _ => (reflect S g l t).2 _ (limited_const S g (fun _ => some (.var z)))) ()

theorem congr {v w : Fin n → F.Value a} (u : Lift (system S g l) a () v)
    (e : ∀ i, S.label i = g → v i = w i) : Lift (system S g l) a () w := by
  induction a with
  | atom i =>
    intro z i r c f
    have q : F.read (v i) z = some c := by rw [e i r]; exact f
    obtain ⟨J,b,t⟩ := u z i r c q
    refine ⟨J,b,?_⟩
    intro x y hx hy s
    change F.read (w x) z = F.read (w y) z
    rw [← e x hx,← e y hy]
    exact t x y hx hy s
  | arr t b _ ih =>
    intro j r y x hx
    change r = id at y
    subst r
    exact ih (invoke u hx) (fun i hi => congrArg (fun f : F.Value (t ⇒ b) => f (x i)) (e i hi))

noncomputable def code (F : Frame) (a : Ty) (x : F.Value a) : Frame.PartialCode :=
  open Classical in
  if r : ∃ s, x = (F.view a).up s then Classical.choose r else fun _ => none

theorem encoded {x : F.Value a} (r : Passive F K h a x) :
    x = (F.view a).up (code F a x) := by
  classical
  rw [code,dite_eq_left r.2]
  exact Classical.choose_spec r.2

theorem coordinate (S : Space F K h U m p n) (g : Fin m) (l : n ≤ k) (a : Ty) (j : Fin p) :
    Lift (system S g l) a () (S.get a j) := by
  let s := fun i => code F a (S.get a j i)
  have e : S.get a j = fun i => (F.view a).up (s i) :=
    funext fun i => encoded (S.valid a j i)
  rw [e]
  apply (reflect S g l a).2
  intro z i _ c _
  have pos : ∀ z : Code, 1 ≤ heads z := by
    intro z
    induction z with
    | con | var => exact Nat.le_refl _
    | lam _ ih => exact ih
    | app _ _ _ ih _ => exact Nat.le_trans ih (Nat.le_add_right _ _)
  refine ⟨[j],pos c,?_⟩
  intro x y _ _ eq
  unfold s
  rw [eq _ List.mem_cons_self a]

end Matching.Block
