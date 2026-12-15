import SixMinimum

/-! Only an original parameter can bind functions inside an argument.
At order six the other heads have order at most three. -/
namespace Matching.OnceSix
open OnceFive Ground
variable {Γ : Ctx} {a b : Ty} {m d n j : Nat} {K : List Nat} {P : Problem}

def slots (a : Ty) := if a.order ≤ 2 then 0 else a.arity

theorem slots_pay (a b : Ty) : slots b + charge a ≤ slots (a ⇒ b) := by
  have q : charge a ≤ 1 := by cases a <;> simp [charge]
  by_cases h : (a ⇒ b).order ≤ 2
  · obtain ⟨p,r⟩ := Nat.max_le.mp h
    rw [slots,ite_eq_left r,free_first a (by omega),slots,ite_eq_left h]
    exact Nat.le_refl _
  · unfold slots
    rw [ite_eq_right h,Ty.arity]; split <;> omega

def Locals (m : Nat) (Γ : Ctx) := ∀ {a} (x : Var Γ a), a.order ≤ 5 ∧
  (m ≤ x.level → a.order ≤ 3)

theorem locals_push (h : Locals m Γ) (p : a.order ≤ 3) : Locals m (a :: Γ) := by
  intro _ x
  cases x with
  | vz => exact ⟨by omega,fun _ => p⟩
  | vs i => exact h i

def Hidden (K : List Nat) (d : Nat) (a : Ty) := d ∉ K → a.order ≤ 3

theorem reserve (P : Problem) (K : List Nat) (d : Nat)
    (v : Hidden K d (a ⇒ b)) (g : a ∈ P.palette) :
    fee P K (d+1) + slots a ≤ fee P K d := by
  have e := pay P K d
  have l : a.arity ≤ block P := le_peak (List.mem_map.mpr ⟨_,g,rfl⟩)
  by_cases h : d ∈ K
  · rw [ite_eq_left h] at e
    rw [slots]; split <;> omega
  · rw [ite_eq_right h] at e
    have w := (Nat.max_le.mp (v h)).1
    rw [slots,ite_eq_left (show a.order ≤ 2 by omega)]
    exact e

/-- The first implication treats bodies, the second treats neutral heads
with any number of supplied arguments, including partial applications. -/
theorem bounded (z : Stable P n j) (t : Tm Γ a) (u : Uses [] t)
    (k : Normal t) (q : bill m K d t = 0) (l : Locals m Γ) (g : Room P n Γ)
    (w : (higher Γ).length + fee P K d ≤ n) :
    (a ∈ P.palette → a.order ≤ 4 → (higher Γ).length + fee P K d + slots a ≤ n →
      Can P j t) ∧
    (Clear t → 2 ≤ a.order → a ∈ P.palette ∧ a.order ≤ 5 ∧ Hidden K d a ∧ Can P j t) := by
  induction t generalizing d with
  | @var Γ a x =>
    have p := g.1 x.mem
    have can := pack z g p (.var x)
    refine ⟨fun _ _ _ => can,fun _ _ => ⟨p,(l x).1,?_,can⟩⟩
    intro h
    rw [bill,ite_eq_right h,tax] at q
    exact (l x).2 (by split at q <;> omega)
  | @con Γ a i =>
    rcases (show Allowed [] a i from u) with e|⟨b,rfl,rfl⟩
    · cases e
    · refine ⟨fun p _ _ => pack z g p .con,?_⟩
      intro _ h
      have pos : (Ty.atom b).order = 1 := rfl
      omega
  | @lam a Γ b t ih =>
    refine ⟨?_,fun h => False.elim h⟩
    intro p o s
    obtain ⟨ma,mb⟩ := palette_closed p
    obtain ⟨oa,ob⟩ := Nat.max_le.mp o
    have h : (higher (a :: Γ)).length + fee P K d + slots b ≤ n := by
      rw [higher_cons]
      have e := slots_pay a b
      omega
    exact bind z g p ((ih u k q (locals_push l (by omega))
      ⟨extendCtx g.1 ma,by omega⟩ (by omega)).1 mb ob h)
  | @app Γ a b f s left right =>
    rw [Normal] at k
    rw [bill] at q
    have high : 2 ≤ (a ⇒ b).order := Nat.le_trans (Nat.succ_le_succ a.pos) (Nat.le_max_left _ _)
    obtain ⟨p,v,h,c⟩ := (left u.1 k.2.1 (Nat.eq_zero_of_add_eq_zero_right q) l g w).2 k.1 high
    obtain ⟨ma,mb⟩ := palette_closed p
    obtain ⟨oa,ob⟩ := Nat.max_le.mp v
    have r := reserve P K d h ma
    have bnd := (right u.2 k.2.2 (Nat.eq_zero_of_add_eq_zero_left q) l g
      (by omega)).1 ma (by omega) (by omega)
    have e := combine z g p c bnd
    exact ⟨fun _ _ _ => e,fun _ _ => ⟨mb,ob,fun i => (Nat.max_le.mp (h i)).2,e⟩⟩

end Matching.OnceSix
