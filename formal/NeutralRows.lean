import NeutralProduct

/-! Ordinary tests use arbitrary closed arguments and ask for F a
or the leaf a. Compare the assigned answer with the original equation
by conversion in both cases. -/
namespace Matching.Neutral.Branch

open Rows Star

variable {n : Nat} {a : Ty}

inductive Args : Nat → Type where
  | nil : Args 0
  | cons {n : Nat} (q : Tm [] B) (f : Tm [] D) (z : Tm [] O)
      (r : Args n) : Args (n+1)

def fill : {n : Nat} → Args n → Tm [] (tele n) → Tm [] O
  | _, .nil, u => u
  | _, .cons q f z r, u => fill r (.app (.app (.app u q) f) z)

def run : {n : Nat} → Args n → U n → A
  | _, .nil, u => u
  | _, .cons q f z r, u => run r (u (target.denote q) (target.denote f) (target.denote z))

theorem run_eq (r : Args n) (u : Tm [] (tele n)) :
    target.denote (fill r u) = run r (target.denote u) := by
  induction r with
  | nil => rfl
  | cons q f z r ih => exact ih _

structure Trial (n : Nat) where
  g : Tm [] D
  args : Args n
  full : Bool

def goal (b : Bool) : Tm [] O := if b then sample.rhs else .con 1
def observe (b : Bool) : Code := if b then goalCode else .con 1

def Pass (t : body n) (r : Trial n) :=
  Conv (fill r.args (.app t r.g)) (goal r.full)

def Forces (l : List (Trial n)) :=
  ∀ t : body n, (∀ r ∈ l, Pass t r) → Conv (result t) sample.rhs

theorem passes (t : body n) (r : Trial n) : Pass t r ↔
    target.read (run r.args (target.denote t (target.denote r.g))) 0 = some (observe r.full) := by
  have at_goal (b : Bool) : target.observe (goal b) = some (observe b) := by
    cases b <;> rfl
  have code (b : Bool) : nf (goal b) = observe b := by cases b <;> rfl
  have eq := run_eq r.args (.app t r.g)
  change target.denote (fill r.args (.app t r.g)) =
    run r.args (target.denote t (target.denote r.g)) at eq
  erw [← eq]
  constructor
  · intro p
    have e := Conv.semantic target.interp p target.env
    change target.denote (fill r.args (.app t r.g)) = target.denote (goal r.full) at e
    rw [e]
    exact at_goal _
  · intro p
    apply conv_iff.mpr
    erw [code]
    exact ((target.accurate_nf (fill r.args (.app t r.g))).1 _ p).symm

theorem split_run (r : Args n) (q : V B) (l u : U n) :
    run r (node n q l u) = q (run r l) (run r u) := by
  induction r with
  | nil => rfl
  | cons b f z r ih =>
    erw [run,node_eq,ih]
    rfl

def image (w : Path n → Bool) (g : Tm [] D) (v : Tm [] O) (r : Args n) :=
  run r (wval n w (target.denote g) (target.denote v))

theorem image_eq (w : Path (n+1) → Bool) (g : Tm [] D) (v : Tm [] O)
    (q : Tm [] B) (f : Tm [] D) (z : Tm [] O) (r : Args n) :
    image w g v (.cons q f z r) =
      target.denote q (image (fun s => w (.step false s)) f v r)
        (image (fun s => w (.step true s)) g z r) := by
  unfold image
  erw [run,build_eq,split_run]

theorem seed_image (w : Path n → Bool) (r : Trial n) :
    Pass (tree w) r ↔ target.read (image w r.g (.con 1) r.args) 0 = some (observe r.full) := by
  erw [passes,tree_eq]
  rfl

theorem leaf_unchanged (w : Path 0 → Bool) (g : Tm [] D) (v : Tm [] O) (j l : Nat) :
    target.read (image (clean 0) g v .nil) j = some (.con l) ↔
      target.read (image w g v .nil) j = some (.con l) := by
  let K := symbols g ++ symbols v
  have hg : Inside target K (k := 3) (by decide) D (target.denote g) :=
    Ceiling.denoted (allowed_term (fun _ e => List.mem_append_left _ e))
  have hv : Inside target K (k := 3) (by decide) O (target.denote v) :=
    Ceiling.denoted (allowed_term (fun _ e => List.mem_append_right _ e))
  have e := Star.twice_bit hg hv j l
  change target.read (target.denote g (target.denote v)) j = some (.con l) ↔
    target.read (eval target.interp (extend (target.denote v) (extend (target.denote g) target.env))
      (if w .nil then (.app (.var (.vs .vz)) (.app (.var (.vs .vz)) (.var .vz)) :
        Tm [O,D] O) else .app (.var (.vs .vz)) (.var .vz))) j = some (.con l)
  cases w .nil
  · exact Iff.rfl
  · exact e

theorem apart (r : Args n) (g : Tm [] D) (v : Tm [] O) (u w : Path n → Bool)
    (p : ∀ s, u s = false ∨ w s = false) :
    Choice target goalCode O (image (clean n) g v r) (image u g v r) (image w g v r) := by
  induction r generalizing g v with
  | nil =>
    intro j
    constructor
    · have same (y : Path 0 → Bool) (e : y .nil = false) : y = clean 0 := by
        funext s
        cases s
        exact e
      rcases p .nil with e|e
      · rw [same u e]; exact .inl Iff.rfl
      · rw [same w e]; exact .inr Iff.rfl
    · intro t m l
      simp only [Code.parts,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · exact (Nat.lt_irrefl _ l).elim
      · exact ⟨leaf_unchanged _ _ _ _ _,leaf_unchanged _ _ _ _ _⟩
      · exact ⟨leaf_unchanged _ _ _ _ _,leaf_unchanged _ _ _ _ _⟩
  | cons q f z r ih =>
    have h : Inside target (symbols q) (k := 3) (by decide) B (target.denote q) :=
      Ceiling.denoted (allowed_term (fun _ e => e))
    have t := choose_fixed (c := goalCode) (d := 3) (by decide) h
    erw [image_eq,image_eq,image_eq]
    exact t _ _ _ (ih f v _ _ (fun s => p (.step false s)))
      _ _ _ (ih g z _ _ (fun s => p (.step true s)))

theorem matters {r : Trial n} (p : Pass (tree (clean n)) r) (s : Path n)
    (m : ¬ Pass (tree (flip s)) r) : r.full = true := by
  have w := (apart r.args r.g (.con 1) (flip s) (clean n) (fun _ => .inr rfl) 0).2
    (.con 1) (by simp [Code.parts]) (by decide)
  cases e : r.full with
  | true => rfl
  | false =>
    apply False.elim
    apply m
    apply (seed_image _ _).mpr
    have v := (seed_image _ _).mp p
    rw [e] at v ⊢
    exact w.1.mp v

theorem unique {r : Trial n} (p : Pass (tree (clean n)) r) {s t : Path n}
    (m : ¬ Pass (tree (flip s)) r) (k : ¬ Pass (tree (flip t)) r) : s = t := by
  have a := matters p s m
  have b := (seed_image _ _).mp p
  rw [a] at b
  apply Classical.byContradiction
  intro ne
  have d (u : Path n) : flip s u = false ∨ flip t u = false := by
    by_cases h : s = u
    · subst u; exact .inr (decide_eq_false (fun e => ne e.symm))
    · exact .inl (decide_eq_false h)
  rcases (apart r.args r.g (.con 1) (flip s) (flip t) d 0).1 with e|e
  · apply m
    apply (seed_image _ _).mpr
    rw [a]
    exact e.mp b
  · apply k
    apply (seed_image _ _).mpr
    rw [a]
    exact e.mp b

theorem necessary (l : List (Trial n)) (p : ∀ r ∈ l, Pass (tree (clean n)) r)
    (k : Forces l) : 2^n ≤ (l.filter Trial.full).length := by
  have need (s : Path n) : ∃ r ∈ l, ¬ Pass (tree (flip s)) r := by
    apply Classical.byContradiction
    intro no
    exact failed s (k _ (fun r m => Classical.byContradiction (fun e => no ⟨r,m,e⟩)))
  let f := fun s => Classical.choose (need s)
  have spec (s : Path n) : f s ∈ l ∧ ¬ Pass (tree (flip s)) (f s) :=
    Classical.choose_spec (need s)
  have nd : ((paths n).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (once n)
    intro s t ne h
    apply ne
    exact unique (p _ (spec s).1) (spec s).2 (h.symm ▸ (spec t).2)
  have sub : (paths n).map f ⊆ l.filter Trial.full := by
    intro r m
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
    exact List.mem_filter.mpr ⟨(spec s).1,matters (p _ (spec s).1) s (spec s).2⟩
  have e := nd.length_le_of_subset sub
  rwa [List.length_map,count] at e

end Matching.Neutral.Branch
