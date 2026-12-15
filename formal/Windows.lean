import Charged
import Restricted

namespace Matching.StretchWidth
open Visibility Live

variable {Γ : Ctx} {a b : Ty} {m : Mark} {r : Roles Γ} {k c n : Nat} {q : Bool}
  {P : Problem}

def Goal (k c n : Nat) (r : Roles Γ) (q : Bool) (m : Mark) (t : Tm Γ a) :=
  Long t → (q = false → ceiling a ≤ c) → Local k r q m t →
    old m t + k + skip m a + cost k c r q t ≤ n → narrow n t = true

def Prefix (k c n : Nat) (r : Roles Γ) (m : Mark) (t : Tm Γ a) :=
  Head t → Local k r false m t →
    old m t + k + cost k c r false t ≤ n + credit k r t → narrow n t = true

theorem at_head {t : Tm Γ a} (l : Head t) (h : Local k r false m t)
    (d : old m t + k + cost k c r false t ≤ n + credit k r t) : width t ≤ n := by
  have le := enough k c l r
  have x := root_bound h
  omega

theorem atomic {i : Nat} {t : Tm Γ (.atom i)} (g : Prefix k c n r m t) :
    Goal k c n r q m t := by
  intro l _ h d
  cases l with
  | base ht =>
    cases ht with
    | var => exact g (.var _) h (Nat.le_trans (Nat.le_trans
        (Nat.add_le_add_right (Nat.le_add_right _ _) _) d) (Nat.le_add_right _ _))
    | con => rfl
    | app f u => exact g (.app f u) h (Nat.le_trans (Nat.le_trans
        (Nat.add_le_add_right (Nat.le_add_right _ _) _) d) (Nat.le_add_right _ _))

theorem pay {u v s w x y : Nat}
    (a : u + s + w + y ≤ v + x) (b : v + k + x ≤ n + y) : u + k + s + w ≤ n := by
  omega

theorem lift (t : Tm Γ a) (r : Roles Γ) (q : Bool) (m : Mark)
    (p : Ready r c) (e : starts m Γ.length) :
    Goal k c n r q m t ∧ Prefix k c n r m t := by
  induction t generalizing q m with
  | var x =>
    have g : Prefix k c n r m (.var x) := fun l h d => decide_eq_true (at_head l h d)
    refine ⟨?_,g⟩
    intro l
    cases l
    exact fun a v z => atomic g (.base (.var _)) a v z
  | con => exact ⟨fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  | @lam a Γ b t ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro l u h d
    cases l with
    | lam ht =>
      refine (Bool.and_eq_true _ _).mpr ⟨decide_eq_true ?_,?_⟩
      · have y := root_bound h
        omega
      · have v := (ih (more r q) q m (ready_more p u) (starts_more e)).1
        apply v ht (fun z => (smaller (u z)).2) h.2
        have o := old_lam t e
        have eq : cost k c r q (.lam t) = cost k c (more r q) q t := by
          simp only [cost,Tally.count,Tally.below,Tally.charge,fixed,Bool.false_eq_true,
            ite_false,Nat.add_zero,code,AtomPath.changes,Ty.result]
        apply Nat.le_trans _ d
        apply Nat.add_le_add _ (Nat.le_of_eq eq.symm)
        omega
  | @app Γ a b f t l h =>
    have g : Prefix k c n r m (.app f t) := by
      intro hd v d
      have u := at_head hd v d
      cases hd with
      | app hf ht =>
        refine (Bool.and_eq_true _ _).mpr ⟨decide_eq_true u,(Bool.and_eq_true _ _).mpr ⟨?_,?_⟩⟩
        · apply (l r false m p e).2 hf v.2.1
          obtain ⟨x,y⟩ := left k c r f t
          exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (old_left m f t) _) x)
            (Nat.le_trans d (Nat.add_le_add_left y _))
        · apply (h r (fixed r f) (enter r m f) p (starts_arg e r f)).1 ht
            (fun z => (smaller (ready_head hf p z)).1) v.2.2
          exact pay (right p v hf) d
    refine ⟨?_,g⟩
    intro l
    cases l with | base h => exact fun a v z => atomic g (.base h) a v z

def cap (P : Problem) := peak (P.unknowns.map ceiling)
def target (P : Problem) (k : Nat) := Tally.total (price k) P.result (nf P.rhs)
def bound (P : Problem) (k : Nat) :=
  (k + cap P) + (target P k + AtomPath.fuel P * (k + cap P))

theorem width (h : Within P k) : ExistsWidth P (bound P k) := by
  obtain ⟨σ,s⟩ := exists_min h
  refine ⟨σ,s.1,?_⟩
  intro a i
  obtain ⟨l,v⟩ := s.2.1 i
  have c : ceiling a ≤ cap P := le_peak (List.mem_map.mpr ⟨_,i.mem,rfl⟩)
  have d : block a ≤ cap P := Nat.le_trans (block_le a) c
  have z : Tally.count (price k) closedRoles false (σ i) ≤ target P k :=
    Nat.le_trans (portion _ σ i) (paid s (fun _ _ => rfl))
  have w := Nat.mul_le_mul_right (k + cap P) (component s i)
  have b : old none (σ i) = 0 := by rw [outside]; rfl
  refine ⟨l,(lift _ _ _ _ (c := cap P) (by intro _ x; cases x) (Nat.le_refl _)).1
    l (fun _ => c) v ?_⟩
  rw [skip,b,cost,bound]
  exact Nat.add_le_add (by omega) (Nat.add_le_add z w)

def solve (P : Problem) (k : Nat) := Live.solve P (bound P k)

theorem covers (h : Within P k) : solve P k = true := (exact_width _ _).mpr (width h)

theorem sound (h : solve P k = true) : Solvable P := by
  obtain ⟨σ,s,_⟩ := (exact_width _ _).mp h
  exact ⟨σ,s⟩

theorem decision (f : Problem → Nat) (h : ∀ P, Solvable P → Within P (f P)) (P : Problem) :
    solve P (f P) = true ↔ Solvable P := ⟨sound,fun s => covers (h P s)⟩

end Matching.StretchWidth
