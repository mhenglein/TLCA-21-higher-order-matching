import Normal

/-!
Finite, ordered domains and complete decision trees for both test pairs.
All table levels use ordinary function types. No huge list is evaluated.
-/
namespace Matching.StirlingBound
noncomputable section
open Classical

structure Domain (I : Type) where
  rows : List I
  all : ∀ i, i ∈ rows
  once : rows.Nodup

variable {I R : Type}

def put (i : I) (b : Bool) (f : I → Bool) : I → Bool :=
  fun j => if j = i then b else f j

def strings : List I → List (I → Bool)
  | [] => [fun _ => false]
  | i :: l => (strings l).map (put i false) ++ (strings l).map (put i true)

theorem string_count (l : List I) : (strings l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [strings, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

theorem outside {l : List I} {f : I → Bool} (h : f ∈ strings l) {i : I}
    (m : i ∉ l) : f i = false := by
  induction l generalizing f with
  | nil => rw [List.mem_singleton.mp h]
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at m
    simp only [strings, List.mem_append, List.mem_map] at h
    rcases h with ⟨g,hg,rfl⟩ | ⟨g,hg,rfl⟩ <;> simp [put, m.1, ih hg m.2]

theorem string_once (l : List I) (h : l.Nodup) : (strings l).Nodup := by
  induction l with
  | nil => simp [strings]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    have each (b : Bool) : ((strings l).map (put i b)).Nodup := by
      apply List.pairwise_map.mpr
      refine (ih hl).imp_of_mem ?_
      intro f g hf hg ne e
      apply ne
      funext j
      by_cases hj : j = i
      · subst j; rw [outside hf hi, outside hg hi]
      · simpa [put, hj] using congrFun e j
    refine List.nodup_append.mpr ⟨each _,each _,?_⟩
    intro f hf g hg e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hg
    simpa [put] using congrFun e i

theorem string_all (l : List I) (f : I → Bool) :
    ∃ g ∈ strings l, ∀ i ∈ l, g i = f i := by
  induction l with
  | nil => exact ⟨_, List.mem_singleton_self _, by simp⟩
  | cons i l ih =>
    obtain ⟨g,hg,agree⟩ := ih
    refine ⟨put i (f i) g, ?_, ?_⟩
    · rw [strings, List.mem_append]
      cases f i
      · exact .inl (List.mem_map.mpr ⟨_,hg,rfl⟩)
      · exact .inr (List.mem_map.mpr ⟨_,hg,rfl⟩)
    · intro j hj
      by_cases e : j = i
      · simp [put,e]
      · simp [put,e,agree j ((List.mem_cons.mp hj).resolve_left e)]

def Domain.bits (d : Domain I) : Domain (I → Bool) where
  rows := strings d.rows
  once := string_once _ d.once
  all f := by
    obtain ⟨g,h,p⟩ := string_all d.rows f
    rw [← show g = f from funext fun i => p i (d.all i)]
    exact h

theorem bits_length (d : Domain I) : d.bits.rows.length = 2 ^ d.rows.length :=
  string_count _

theorem missing (d : Domain I) (l : List R) (read : R → I → Bool)
    (small : l.length < 2 ^ d.rows.length) :
    ∃ H : I → Bool, ∀ r ∈ l, read r ≠ H := by
  apply Classical.byContradiction
  intro h
  have sub : d.bits.rows ⊆ l.map read := by
    intro H _
    apply Classical.byContradiction
    intro p
    exact h ⟨H,fun r hr e => p (List.mem_map.mpr ⟨r,hr,e⟩)⟩
  have bad := d.bits.once.length_le_of_subset sub
  rw [bits_length, List.length_map] at bad
  exact Nat.not_le.mpr small bad

def chooseBit (b : Bool) (x y : R) := if b then y else x

/-- Both children are built. A query can be an arbitrary binary operation. -/
def tree (op : I → R → R → R) (leaf : (I → Bool) → R) :
    List I → (I → Bool) → R
  | [], f => leaf f
  | i :: l, f => op i (tree op leaf l (put i false f)) (tree op leaf l (put i true f))

def run (d : Domain I) (op : I → R → R → R) (leaf : (I → Bool) → R) :=
  tree op leaf d.rows (fun _ => false)

theorem run_map {S : Type} (d : Domain I) (op : I → R → R → R)
    (leaf : (I → Bool) → R) (e : R → S) (q : I → S → S → S)
    (h : ∀ i x y, e (op i x y) = q i (e x) (e y)) :
    e (run d op leaf) = run d q (fun f => e (leaf f)) := by
  suffices ∀ l f, e (tree op leaf l f) = tree q (fun g => e (leaf g)) l f from this _ _
  intro l
  induction l with
  | nil => intro f; rfl
  | cons i l ih => intro f; rw [tree, tree, h, ih, ih]

theorem run_closed (d : Domain I) (op : I → R → R → R) (leaf : (I → Bool) → R)
    (P : R → Prop) (node : ∀ i x y, P x → P y → P (op i x y))
    (base : ∀ g, P (leaf g)) : P (run d op leaf) := by
  suffices ∀ l f, P (tree op leaf l f) from this _ _
  intro l
  induction l with
  | nil => exact base
  | cons i l ih => exact fun f => node i _ _ (ih _) (ih _)

theorem lookup (d : Domain I) (v : I → Bool) (leaf : (I → Bool) → R) :
    run d (fun i => chooseBit (v i)) leaf = leaf v := by
  suffices ∀ l f, (∀ j, j ∉ l → f j = v j) →
      tree (fun i => chooseBit (v i)) leaf l f = leaf v from
    this d.rows _ (fun j n => (n (d.all j)).elim)
  intro l
  induction l with
  | nil =>
    intro f h
    rw [show f = v from funext fun j => h j (by simp)]
    rfl
  | cons i l ih =>
    intro f h
    have p : ∀ j, j ∉ l → put i (v i) f j = v j := by
      intro j n
      by_cases e : j = i
      · simp [put,e]
      · simp [put,e,h j (by simp [n,e])]
    have z := ih _ p
    rw [tree]
    cases e : v i <;> rw [e] at z <;> exact z

/-- A constant level erases all differences below it, even when the
    operations above it are arbitrary and copy or discard children. -/
theorem constant_level (d : Domain I) (op : I → R → R → R) (i : I)
    (h : ∃ c, ∀ x y, op i x y = c) (f g : (I → Bool) → R) : run d op f = run d op g := by
  suffices ∀ l, i ∈ l → ∀ a, tree op f l a = tree op g l a from this _ (d.all i) _
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    intro m a
    rw [tree,tree]
    rcases List.mem_cons.mp m with rfl | p
    · obtain ⟨_,k⟩ := h; rw [k,k]
    · rw [ih p,ih p]

end
end Matching.StirlingBound
