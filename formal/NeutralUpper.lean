import NeutralRows

/-! A matching upper bound valid for arbitrary bodies under the
given prefix. The complete list is computed from the depth alone. -/
namespace Matching.Neutral.Branch

open Star

variable {n : Nat}

def along : {n : Nat} → Path n → Args n
  | _, .nil => .nil
  | _, .step false s => .cons first (.con 2) (.con 1) (along s)
  | _, .step true s => .cons second ident (.con 1) (along s)

def trial (s : Path n) : Trial n := ⟨.con 2,along s,true⟩
def list (n : Nat) := (paths n).map trial

theorem selected (s : Path n) :
    image (clean n) (.con 2) (.con 1) (along s) = seed arg := by
  induction s with
  | nil => rfl
  | step b s ih =>
    cases b <;> erw [along,image_eq] <;> exact ih

theorem accepted (r : Trial n) (m : r ∈ list n) : Pass (tree (clean n)) r := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
  apply (seed_image _ _).mpr
  change target.read (image (clean n) (.con 2) (.con 1) (along s)) 0 = some goalCode
  rw [selected]
  rfl

theorem at_zero (u v : A) (e : target.read u 0 = target.read v 0) : u = v := by
  apply Fork.read_ext
  intro j
  cases j with
  | zero => exact e
  | succ j =>
    have l : ¬ j+1 < target.limit := Nat.not_lt.mpr (Nat.succ_pos j)
    simp [Frame.read,l]

theorem on_seed (x : A) {m : Nat} {c : Code} (e : target.read (seed x) m = some c) :
    m = 0 ∧ x = arg := by
  change target.read (target.clip (fun j => Frame.combine O (some (.con 2)) (target.read x j))) m =
    some c at e
  obtain ⟨l,k,w⟩ := (target.clipped _ _ _).mp e
  have z : m = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l)
  subst m
  refine ⟨rfl,at_zero _ _ ?_⟩
  cases eq : target.read x 0 with
  | none => rw [eq] at k; cases k
  | some t =>
    rw [eq] at k
    cases k
    change Code.app O (.con 2) t ∈ [goalCode,.con 2,.con 1] at w
    simp [goalCode] at w
    rw [w]
    rfl

theorem sufficient_argument (H : Tm [] D) (h : target.denote H arg = seed arg) :
    Positive.Preserves target D [] seed (target.denote H) := by
  intro Γ ρ w u v rel Δ τ k c e
  obtain ⟨z,p⟩ := on_seed _ e
  have q := rel τ k (.con 1)
  rw [z,p] at q
  have same : target.denote v = arg := at_zero _ _ (q rfl)
  rw [p] at e
  erw [same,h]
  exact e

theorem step (u : Tm [] (tele (n+1)))
    (l : norm n (target.denote u lft seed arg) = seed arg)
    (r : norm n (target.denote u rgt one arg) = seed arg) :
    norm (n+1) (target.denote u) = seed arg := by
  let P : Tm [] (D ⇒ O) := .lam (.app (sub empty (fold n))
    (.app (.app (.app (sub empty u) (sub empty first)) (.var .vz)) (.con 1)))
  let H : Tm [] D := .lam (.app (sub empty (fold n))
    (.app (.app (.app (sub empty u) (sub empty second)) (sub empty ident)) (.var .vz)))
  have pe (f : V D) : target.denote P f = norm n (target.denote u lft f arg) := by
    let e : Assignment target.Base [D] := extend f target.env
    change eval target.interp e (sub empty (fold n))
      (eval target.interp e (sub empty u) (eval target.interp e (sub empty first)) f arg) = _
    simp only [closed]
  have he : target.denote H = fun z => norm n (target.denote u rgt one z) := by
    funext z
    let e : Assignment target.Base [O] := extend z target.env
    change eval target.interp e (sub empty (fold n))
      (eval target.interp e (sub empty u) (eval target.interp e (sub empty second))
        (eval target.interp e (sub empty ident)) z) = _
    simp only [closed]
  have h : Positive.Preserves target D [] seed (target.denote H) :=
    sufficient_argument H (by erw [he]; exact r)
  have a := Positive.identity target P (fun j => j) weak_id (.con 2) H h
    (fun j => j) weak_id goalCode
  change target.read (target.denote P seed) 0 = some goalCode →
    target.read (target.denote P (target.denote H)) 0 = some goalCode at a
  erw [pe,l,pe,he] at a
  erw [fold_eq]
  exact at_zero _ _ (a rfl)

theorem enough (u : Tm [] (tele n))
    (p : ∀ s : Path n, run (along s) (target.denote u) = seed arg) :
    norm n (target.denote u) = seed arg := by
  induction n with
  | zero => exact p .nil
  | succ n ih =>
    apply step
    · apply ih (.app (.app (.app u first) (.con 2)) (.con 1))
      exact fun s => p (.step false s)
    · apply ih (.app (.app (.app u second) ident) (.con 1))
      exact fun s => p (.step true s)

theorem forces (n : Nat) : Forces (list n) := by
  intro t p
  apply (solution _).mpr
  apply enough (.app t (.con 2))
  intro s
  have k := (passes t (trial s)).mp (p _ (List.mem_map.mpr ⟨s,covers s,rfl⟩))
  exact at_zero _ _ k

theorem exact_size (n : Nat) :
    (∃ l : List (Trial n), l.length = 2^n ∧
      (∀ r ∈ l, Pass (tree (clean n)) r) ∧ Forces l) ∧
    ∀ l : List (Trial n), (∀ r ∈ l, Pass (tree (clean n)) r) → Forces l →
      2^n ≤ (l.filter Trial.full).length :=
  ⟨⟨list n,by simp [list,count],accepted,forces n⟩,necessary⟩

end Matching.Neutral.Branch
