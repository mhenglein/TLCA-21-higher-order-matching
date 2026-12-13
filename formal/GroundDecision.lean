import GroundBranch
import Fan

/-! If each finite branch passes the existing semantic test, its
    computed width bound transfers to the original input. The guard
    itself is decidable, separately from the sufficient grammar below. -/
namespace Matching.GroundSite
open Demand Visibility Live

variable {Γ : Ctx} {a : Ty} {i : Nat} {e : Expr Γ i} {t : Out [] i}

def problem (e : Expr Γ i) (t : Out [] i) : Problem := ⟨Γ,Base i,term e,t⟩
def accepts (e : Expr Γ i) (t : Out [] i) :=
  (branches e t).all fun p => guard p.problem (heads (nf p.right))

def bound (e : Expr Γ i) (t : Out [] i) :=
  peak ((branches e t).map fun p => widthLimit p.problem (heads (nf p.right)))

theorem wider (x : Tm Γ a) {m n : Nat} (h : m ≤ n) (v : narrow m x = true) :
    narrow n x = true := by
  induction x with
  | var => exact decide_eq_true (Nat.le_trans (root v) h)
  | con => rfl
  | lam _ ih =>
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (Nat.le_trans (root v) h),
      ih ((Bool.and_eq_true _ _).mp v).2⟩
  | app _ _ ih ij =>
    have p := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp v).2
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (Nat.le_trans (root v) h),
      (Bool.and_eq_true _ _).mpr ⟨ih p.1,ij p.2⟩⟩

theorem sufficient (h : accepts e t = true) (q : Solvable (problem e t)) :
    ExistsWidth (problem e t) (bound e t) := by
  obtain ⟨σ,s⟩ := q
  obtain ⟨p,m,w⟩ := (exact_branches σ e t).mpr s
  have ok := guard_iff.mp (List.all_eq_true.mp h p m)
  obtain ⟨τ,u,d⟩ := Demand.sufficient (P := p.problem) ok ⟨σ,w⟩
  have le : widthLimit p.problem (heads (nf p.right)) ≤ bound e t :=
    le_peak (List.mem_map.mpr ⟨_,m,rfl⟩)
  exact ⟨τ,(exact_branches τ e t).mp ⟨_,m,u⟩,fun j => ⟨(d j).1,wider _ le (d j).2⟩⟩

def solve (e : Expr Γ i) (t : Out [] i) := Live.solve (problem e t) (bound e t)

theorem decision (h : accepts e t = true) : solve e t = true ↔ Solvable (problem e t) := by
  rw [solve,exact_width]
  exact ⟨fun ⟨σ,s,_⟩ => ⟨σ,s⟩,sufficient h⟩

def Safe (x : Out [a] i) := ∀ F : Frame, Valid F (a ⇒ Base i) (F.denote (.lam x))

def Regular : Expr [a] i → Prop
  | .leaf x => Safe x
  | .gate f c => (∀ v : Out [] i, Safe (.app f (sub empty v))) ∧ Regular c
  | .fork _ l r => Regular l ∧ Regular r

theorem safe_bin (r : Nat) {x y : Out [a] i} (p : Safe x) (q : Safe y) :
    Safe (bin r x y) := fun F => Demand.fork (i := i) (a := a) r _ _ (p F) (q F)

theorem safe_branches {e : Expr [a] i} (h : Regular e) (t : Out [] i) :
    ∀ p ∈ branches e t, Safe p.left := by
  induction e generalizing t with
  | leaf x =>
    intro p m
    rw [branches,List.mem_singleton] at m
    exact m.symm ▸ (show Safe x from h)
  | gate f c ih =>
    intro p m
    rw [branches,List.mem_cons] at m
    rcases m with rfl | m
    · exact safe_bin 0 (h.1 _) (h.1 _)
    · obtain ⟨v,_,k⟩ := List.mem_flatMap.mp m
      obtain ⟨u,d,rfl⟩ := List.mem_map.mp k
      exact safe_bin 0 (h.1 _) (ih h.2 _ u d)
  | fork r l u ih ij =>
    intro p m
    rw [branches] at m
    split at m
    · obtain ⟨x,k,v⟩ := List.mem_flatMap.mp m
      obtain ⟨y,d,rfl⟩ := List.mem_map.mp v
      exact safe_bin 0 (ih h.1 _ _ k) (ij h.2 _ _ d)
    · cases m

theorem covers {e : Expr [a] i} (h : Regular e) (t : Out [] i) : accepts e t = true := by
  exact List.all_eq_true.mpr (fun p m => single_guard _ _ (safe_branches h t p m _))

end Matching.GroundSite
