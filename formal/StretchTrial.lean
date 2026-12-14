import CallbackDecide

namespace Matching.StretchOps

open Callback

/-- No reflection requirement on cut heads. Only the bank entries
have to be syntactic inputs with their own gates. -/
def Check (e : Env Γ) : {a : Ty} → Label Γ a → Point a → Prop
  | _, .bank g, v => Spec e (.bank g) v
  | _, .low _, _ | _, .rigid _, _ => True

structure Inputs (B : Labels Γ) (d : Nat) (e : Env Γ) : Prop where
  valid : ∀ {a} (j : Var Γ a), Trusted d a (e j)
  fresh : ∀ {a} (j : Var Γ a), Cold a (e j)
  spec : ∀ {a} (j : Var Γ a), Check e (B j) (e j)

def Clear (B : Labels Γ) (n : Nat) (X : Batch Γ a) :=
  ∀ d (e : Env Γ), Inputs B d e →
    a.order ≤ 3 → Static (List.range n) a d (readings e X)

variable {Γ Δ : Ctx} {a b : Ty} {i m n d : Nat} {B : Labels Γ} {A : Sig} {e : Env Γ}
  {w : Args Γ i m} {j : Fin m} {X : Batch Γ (K i)}
  {y : Var Γ (H i m)} {g : Panel Γ i m} {t : Tm Δ (H i m)}

theorem Inputs.more (h : Inputs B d e) (le : d ≤ n) : Inputs B n e :=
  ⟨fun j => (h.valid j).more le,h.fresh,h.spec⟩

theorem Inputs.trust (h : Inputs B d e) (t : Tm Γ a) : Trusted d a (value false e t) :=
  fun E => through (e := fun _ => e) (fun j => h.valid j E) false t

theorem Inputs.cold (h : Inputs B d e) (t : Tm Γ a) : Cold a (value false e t) :=
  cold_value h.fresh _

theorem check_shift {v : Point b} {s : Label Γ b} (p : Check e s v) (u : Point a) :
    Check (extendBy u e) s.shifted v := by cases s <;> exact p

theorem Inputs.push {u : Point a} {l : Label (a :: Γ) a}
    (h : Inputs B d e) (q : Trusted d a u) (c : Cold a u)
    (p : Check (extendBy u e) l u) : Inputs (stackL B l) d (extendBy u e) := by
  constructor <;> intro _ j
  · cases j with
    | vz => exact q
    | vs i => exact h.valid i
  · cases j with
    | vz => exact c
    | vs i => exact h.fresh i
  · cases j with
    | vz => exact p
    | vs i => exact check_shift (h.spec i) u

theorem change (h : Inputs B d e) (q : Clear B n X) :
    Changes i d j (table e w j X) := by
  constructor
  · exact fun _ _ => (h.trust _).real
  · intro k p g
    unfold table cells
    rw [vary_off _ _ g,vary_off _ _ g]
  · have v : (fun k => table e w j X k j) = readings e X := by
      funext k; unfold table cells readings; rw [vary_at]
    rw [v]
    exact (q d e h (Nat.le_refl 3)).tests

theorem Clear.paid (h : Inputs B d e) (eq : e y = value false (names false) t)
    (q : loadG e g = gates (host (e y))) (u : Edits A B true n (w j) X) (s : Clear B n X) :
    Paid (readings e (replaceAt y g w j n X)) :=
  splice (F := readings e (replaceAt y g w j n X)) t (change h s)
    (fun _ _ => h.cold _) (fun _ _ => h.trust _) n (kept _ eq (by simp))
    (fun _ p => kept _ eq (fun l => p (Option.some.inj l))) (changed _ eq u.start q _)

theorem Clear.bank {y : Var Γ (H i (m+1))} {g : Panel Γ i (m+1)}
    {v : Args Γ i (m+1)} {k : Fin (m+1)}
    (p : B y = .bank g) (clean : ∀ j, CompleteHead.Clean A true (v j))
    (h : Edits A B true n (v k) X) (s : Clear B n X) :
    Clear B (n+1) (replaceAt y g v k n X) := by
  intro d e r _
  have z : Check e (B y) (e y) := r.spec y
  rw [p] at z
  obtain ⟨_,_,a,b⟩ := z
  exact ⟨fun _ => (r.trust _).real,fixed_values (Edits.bank p clean h).fixed e,
    Clear.paid r a b h s⟩

end Matching.StretchOps
