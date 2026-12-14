import FixedPattern

/-! Two tests fit whenever a branch has a non-leaf child, or two
different rows supply a leaf and a non-leaf. -/
namespace Matching.Fixed.Forest

open Scan (O D P One)
open Adversary.Trim (C one)
open HOM.PCP (Input Solution)
variable {Γ Δ : Ctx} {S T : Ty}

def plain : Goal → Pattern
  | .a => .leaf
  | .c x => .unary (plain x)
  | .p x y => .pair (plain x) (plain y)

theorem plain_out (x : Goal) : out (plain x) = x := by
  induction x <;> simp_all [plain,out]

theorem leaf_slot (x : Goal) : ∃ w, out w = x ∧ Need false w := by
  induction x with
  | a => exact ⟨.zero,rfl,rfl⟩
  | c x ih =>
    obtain ⟨w,rfl,h⟩ := ih
    exact ⟨.unary w,rfl,h⟩
  | p x y l _ =>
    obtain ⟨w,rfl,h⟩ := l
    exact ⟨.pair w (plain y),congrArg _ (plain_out y),Or.inl h⟩

theorem node_slot (x : Goal) (h : x ≠ .a) : ∃ w, out w = x ∧ Need true w := by
  induction x with
  | a => exact False.elim (h rfl)
  | c x ih =>
    by_cases e : x = .a
    · subst x; exact ⟨.step,rfl,rfl⟩
    obtain ⟨w,rfl,k⟩ := ih e
    exact ⟨.unary w,rfl,k⟩
  | p x y l r =>
    by_cases a : x = .a
    · subst x
      by_cases b : y = .a
      · subst y; exact ⟨.fork,rfl,rfl⟩
      obtain ⟨w,rfl,k⟩ := r b
      exact ⟨.pair .leaf w,rfl,Or.inr k⟩
    obtain ⟨w,rfl,k⟩ := l a
    exact ⟨.pair w (plain y),congrArg _ (plain_out y),Or.inl k⟩

theorem both_slots (x : Goal) (h : ¬ Small x) : ∃ w, out w = x ∧ ∀ z, Need z w := by
  induction x with
  | a => exact False.elim (h trivial)
  | c x ih =>
    obtain ⟨w,rfl,k⟩ := ih h
    exact ⟨.unary w,rfl,k⟩
  | p x y _ _ =>
    by_cases a : x = .a
    · obtain ⟨l,rfl,u⟩ := leaf_slot x
      obtain ⟨r,rfl,v⟩ := node_slot y (fun b => h ⟨a,b⟩)
      exact ⟨.pair l r,rfl,fun | false => Or.inl u | true => Or.inr v⟩
    obtain ⟨l,rfl,u⟩ := node_slot x a
    obtain ⟨r,rfl,v⟩ := leaf_slot y
    exact ⟨.pair l r,rfl,fun | false => Or.inr v | true => Or.inl u⟩

def Covers (ws : List Pattern) := ∀ z, ∃ w ∈ ws, Need z w

theorem node_slot_list (ts : List Goal) (h : ∃ t ∈ ts, t ≠ .a) :
    ∃ ws : List Pattern, ws.map out = ts ∧ ∃ w ∈ ws, Need true w := by
  induction ts with
  | nil => simp at h
  | cons t ts ih =>
    obtain ⟨x,k,e⟩ := h
    rcases List.mem_cons.mp k with rfl | k
    · obtain ⟨w,rfl,b⟩ := node_slot x e
      exact ⟨w :: ts.map plain,by simp [List.map_map,Function.comp_def,plain_out],w,.head _,b⟩
    obtain ⟨ws,rfl,v,m,n⟩ := ih ⟨x,k,e⟩
    exact ⟨plain t :: ws,by rw [List.map_cons,plain_out],v,.tail _ m,n⟩

theorem cover (ts : List Goal) (h : ¬ Easy ts) :
    ∃ ws, ws.map out = ts ∧ Covers ws := by
  rcases ts with _|⟨x,_|⟨y,ys⟩⟩
  · exact False.elim (h trivial)
  · obtain ⟨w,rfl,e⟩ := both_slots x h
    exact ⟨[w],rfl,fun z => ⟨w,.head _,e z⟩⟩
  · by_cases a : x = .a
    · have e : ∃ t ∈ y :: ys, t ≠ .a := by
        apply Classical.byContradiction
        intro k
        apply h
        intro t m
        rcases List.mem_cons.mp m with rfl|j
        · exact a
        · exact Classical.byContradiction (fun b => k ⟨t,j,b⟩)
      obtain ⟨ws,p,v,m,n⟩ := node_slot_list _ e
      subst x
      exact ⟨.zero :: ws,by rw [List.map_cons,p]; rfl,
        fun | false => ⟨.zero,.head _,rfl⟩ | true => ⟨v,.tail _ m,n⟩⟩
    obtain ⟨w,rfl,f⟩ := node_slot x a
    obtain ⟨v,rfl,g⟩ := leaf_slot y
    exact ⟨w :: v :: ys.map plain,by simp [List.map_map,Function.comp_def,plain_out],
      fun | false => ⟨v,.tail _ (.head _),g⟩ | true => ⟨w,.head _,f⟩⟩

end Matching.Fixed.Forest
