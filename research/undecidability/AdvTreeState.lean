import AdvTreeOps

/-! Specify the exact output register and prove the primitive operations correct. -/
namespace Matching.Adversary.Run

open Source

def outputState (n : Nat) (s t : Store) (y : Tree) : Prop :=
  t n = bits y ∧ blankAbove n t ∧ below n s t

theorem below_refl {n : Nat} {s : Store} : below n s s := by
  intro i hi
  rfl

theorem below_trans {n : Nat} {s u t : Store}
    (hsu : below n s u) (hut : below n u t) : below n s t := by
  intro i hi
  exact (hut i hi).trans (hsu i hi)

theorem copyUntilFalse_no_nil {i j : Nat} (hij : i ≠ j)
    {s t : Store} (hs : s i = []) :
    ¬ Exec (copyUntilFalse i j) s t := by
  intro h
  rcases h with ⟨u,hpath,hget⟩
  change Path (Exec (pairStep i j)) s u at hpath
  rcases pair_path_shape hij hpath with ⟨a,r,e,uri,urj,other⟩
  have hpr : a = [] ∧ r = [] := by
    have happend : escape a ++ r = [] := (hs.symm.trans e).symm
    cases a with
    | nil =>
        have hr : r = [] := by simpa [escape] using happend
        exact ⟨rfl, hr⟩
    | cons b a =>
        simp [escape] at happend
  rcases hpr with ⟨ha,hr⟩
  rcases hget with ⟨x,hfalse,ht⟩
  rw [uri, hr] at hfalse
  cases hfalse

theorem splitKeep_no_nil {n : Nat} {s t : Store}
    (hs : s n = []) : ¬ Exec (splitKeep n) s t := by
  intro h
  rcases h with ⟨u,hcopy,hrest⟩
  exact copyUntilFalse_no_nil (i := n) (j := n + 1) (by omega) hs hcopy

theorem fstAt_no_nil {n : Nat} {s t : Store}
    (hs : s n = []) : ¬ Exec (fstAt n) s t := by
  intro h
  rcases h with ⟨u,hfirst,hrest⟩
  exact splitKeep_no_nil hs hfirst

theorem sndAt_no_nil {n : Nat} {s t : Store}
    (hs : s n = []) : ¬ Exec (sndAt n) s t := by
  intro h
  change (∃ u, Exec (splitKeep n) s u ∧ _) at h
  rcases h with ⟨u,hfirst,hrest⟩
  exact splitKeep_no_nil hs hfirst

theorem isNodeAt_no_nil {n : Nat} {s t : Store}
    (hs : s n = []) (habove : blankAbove n s) :
    ¬ Exec (isNodeAt n) s t := by
  intro h
  change (∃ a, Exec (fork n (n + 1) (n + 2)) s a ∧ _) at h
  rcases h with ⟨a,hf,hrest⟩
  change (∃ b, Exec (nonemptyAt (n + 1)) a b ∧ _) at hrest
  rcases hrest with ⟨b,hnon,hrest⟩
  have hfk := (fork_iff (i := n) (j := n + 1) (k := n + 2)
    (by omega) (by omega) (by omega)).mp hf
  rcases hfk with ⟨y,z,hy,hz,ha⟩
  have han1 : a (n + 1) = [] := by
    rw [ha]
    have hh : s (n + 1) = [] := habove (n + 1) (by omega)
    have hy0 : y = [] := hy.symm.trans hh
    simp [set, hs, hy0]
  have hna := (nonemptyAt_iff (i := n + 1) (s := a) (t := b)).mp hnon
  rcases hna with ⟨bit,r,hbit,hb⟩
  rw [han1] at hbit
  cases hbit

theorem output_set {n : Nat} {s : Store} {y : Tree}
    (hs : blankAbove n s) :
    outputState n s (set s n (bits y)) y := by
  refine ⟨?_, ?_, ?_⟩
  · simp [set]
  · intro i hi
    have hne : i ≠ n := by omega
    simpa [set, hne] using hs i hi
  · intro i hi
    have hne : i ≠ n := by omega
    simp [set, hne]

theorem output_eq_set {n : Nat} {s t : Store} {y : Tree}
    (hs : blankAbove n s) (h : outputState n s t y) :
    t = set s n (bits y) := by
  rcases h with ⟨htn, htabove, hbelow⟩
  funext i
  by_cases hi : i < n
  · have hne : i ≠ n := by omega
    simpa [set, hne] using hbelow i hi
  · by_cases hi0 : i = n
    · subst i
      simpa [set] using htn
    · have hgt : n < i := by omega
      have hne : i ≠ n := by omega
      simpa [set, hne] using (htabove i hgt).trans (hs i hgt).symm

theorem child_set_eq {n : Nat} {s : Store} {x : Bits}
    (hs : blankAbove n s) :
    set (set s (n + 1) []) n x = set s n x := by
  funext i
  by_cases hi : i = n
  · subst i; simp [set]
  · by_cases hi1 : i = n + 1
    · subst i
      have hh : s (n + 1) = [] := hs (n + 1) (by omega)
      simp [set, hh]
    · simp [set, hi, hi1]

theorem output_of_child_set {n : Nat} {s t : Store} {y : Tree}
    (hs : blankAbove n s)
    (ht : t = set (set s (n + 1) []) n (bits y)) :
    outputState n s t y := by
  rw [ht, child_set_eq hs]
  exact output_set hs

theorem child_set_right_eq {n : Nat} {s : Store} {x : Bits}
    (hs : blankAbove n s) :
    set (set s n x) (n + 1) [] = set s n x := by
  funext i
  by_cases hi : i = n
  · subst i; simp [set]
  · by_cases hi1 : i = n + 1
    · subst i
      have hh : s (n + 1) = [] := hs (n + 1) (by omega)
      simp [set, hh]
    · simp [set, hi, hi1]

theorem output_of_child_right {n : Nat} {s t : Store} {y : Tree}
    (hs : blankAbove n s)
    (ht : t = set (set s n (bits y)) (n + 1) []) :
    outputState n s t y := by
  rw [ht, child_set_right_eq hs]
  exact output_set hs

theorem erase_output {n : Nat} {s t : Store} {x : Tree}
    (_hsn : s n = bits x) (habove : blankAbove n s) :
    Exec (eraseAt n) s t ↔ outputState n s t .nil := by
  constructor
  · intro h
    have ht := (drain_iff (s := s) (t := t)).mp h
    rw [ht]
    simpa [bits] using (output_set (n := n) (s := s) (y := .nil) habove)
  · intro h
    have ht := output_eq_set habove h
    apply (drain_iff (s := s) (t := t)).mpr
    rw [ht]
    simp [bits]

theorem isNil_output {n : Nat} {s t : Store} {x : Tree}
    (hsn : s n = bits x) (habove : blankAbove n s) :
    Exec (isNilAt n) s t ↔
      ∃ y, (x = .nil ∧ y = x) ∧ outputState n s t y := by
  constructor
  · intro h
    change s n = [] ∧ t = s at h
    have hx : x = .nil := by
      apply (bits_eq_nil_iff (x := x)).mp
      rw [← hsn, h.1]
    subst x
    refine ⟨.nil, ⟨rfl,rfl⟩, ?_⟩
    rw [h.2]
    refine ⟨?_, habove, below_refl⟩
    simpa [bits] using hsn
  · rintro ⟨y,⟨hx,hy⟩,h⟩
    subst x
    subst y
    have ht := output_eq_set habove h
    change s n = [] ∧ t = s
    refine ⟨?_, ?_⟩
    · rw [hsn]
      simp [bits]
    · rw [ht]
      have hs0 : s n = [] := by simpa [bits] using hsn
      funext i
      by_cases hi : i = n
      · subst i; simp [bits, set, hs0]
      · simp [set, hi]

theorem isNode_output {n : Nat} {s t : Store} {x : Tree}
    (hsn : s n = bits x) (habove : blankAbove n s) :
    Exec (isNodeAt n) s t ↔
      ∃ y, ((∃ u v, x = .node u v) ∧ y = x) ∧
        outputState n s t y := by
  constructor
  · intro h
    cases x with
    | nil =>
        have hs0 : s n = [] := by simpa [bits] using hsn
        exact False.elim (isNodeAt_no_nil hs0 habove h)
    | node u v =>
        refine ⟨.node u v, ?_⟩
        refine ⟨⟨⟨u,v,rfl⟩, rfl⟩, ?_⟩
        have ht := (isNodeAt_iff (s := s) (t := t) hsn habove).mp h
        rw [ht]
        refine ⟨?_, habove, below_refl⟩
        exact hsn
  · rintro ⟨y,hbody⟩
    rcases hbody with ⟨⟨hshape,hy⟩,h⟩
    rcases hshape with ⟨u,v,hx⟩
    subst x
    subst y
    have ht := output_eq_set habove h
    apply (isNodeAt_iff (s := s) (t := t)
      (hsn := hsn) habove).mpr
    rw [ht]
    funext i
    by_cases hi : i = n
    · subst i
      simpa [set] using hsn.symm
    · simp [set, hi]

theorem fst_output {n : Nat} {s t : Store} {x : Tree}
    (hsn : s n = bits x) (habove : blankAbove n s) :
    Exec (fstAt n) s t ↔
      ∃ y z, x = .node y z ∧ outputState n s t y := by
  constructor
  · intro h
    cases x with
    | nil =>
        have hs0 : s n = [] := by simpa [bits] using hsn
        exact False.elim (fstAt_no_nil hs0 h)
    | node u v =>
        have ht := (fstAt_iff (s := s) (t := t)
          (u := u) (v := v) hsn habove).mp h
        have ht' : t = set (set s (n + 1) []) n (bits u) := by
          rw [ht]
          exact set_set_ne s (by omega) (bits u) []
        exact ⟨u,v,rfl, output_of_child_set habove ht'⟩
  · rintro ⟨y,z,hx,hout⟩
    subst x
    have hchild : t = set (set s (n + 1) []) n (bits y) := by
      rw [child_set_eq habove]
      exact output_eq_set habove hout
    apply (fstAt_iff (s := s) (t := t)
      (u := y) (v := z) hsn habove).mpr
    exact hchild.trans (set_set_ne s (by omega) (bits y) []).symm

theorem snd_output {n : Nat} {s t : Store} {x : Tree}
    (hsn : s n = bits x) (habove : blankAbove n s) :
    Exec (sndAt n) s t ↔
      ∃ z, (∃ y, x = .node y z) ∧ outputState n s t z := by
  constructor
  · intro h
    cases x with
    | nil =>
        have hs0 : s n = [] := by simpa [bits] using hsn
        exact False.elim (sndAt_no_nil hs0 h)
    | node u v =>
        have ht := (sndAt_iff (s := s) (t := t)
          (u := u) (v := v) hsn habove).mp h
        exact ⟨v,⟨u,rfl⟩, output_of_child_right habove ht⟩
  · rintro ⟨z,⟨y,hx⟩,hout⟩
    subst x
    have hchild : t = set (set s n (bits z)) (n + 1) [] := by
      exact (output_eq_set habove hout).trans (child_set_right_eq habove).symm
    exact (sndAt_iff (s := s) (t := t)
      (u := y) (v := z) hsn habove).mpr hchild

theorem output_comp {n : Nat} {s u t : Store} {x y : Tree}
    (h1 : outputState n s u x) (h2 : outputState n u t y) :
    outputState n s t y := by
  exact ⟨h2.1, h2.2.1, below_trans h1.2.2 h2.2.2⟩

theorem fork_input {n : Nat} {s : Store} {x : Tree}
    (hsn : s n = bits x) (habove : blankAbove n s) :
    Exec (fork n (n + 1) (n + 2)) s
      (set (set (set s n []) (n + 1) (bits x))
        (n + 2) (bits x)) := by
  apply (fork_iff (i := n) (j := n + 1) (k := n + 2)
    (by omega) (by omega) (by omega)).mpr
  refine ⟨s (n + 1), s (n + 2), rfl, rfl, ?_⟩
  funext i
  by_cases hi0 : i = n
  · subst i; simp [set]
  · by_cases hi1 : i = n + 1
    · subst i
      have hh : s (n + 1) = [] := habove (n + 1) (by omega)
      simp [set, hsn, hh]
    · by_cases hi2 : i = n + 2
      · subst i
        have hh : s (n + 2) = [] := habove (n + 2) (by omega)
        simp [set, hsn, hh]
      · simp [set, hi0, hi1, hi2]

theorem move_to_blank {i j : Nat} (hij : i ≠ j)
    {s : Store} {x : Bits} (hsj : s j = []) (hsi : s i = x) :
    Exec (move i j) s (set (set s i []) j x) := by
  apply (move_iff hij).mpr
  refine ⟨[], hsj, ?_⟩
  simp [hsi]

theorem below_set_at {n i : Nat} {s : Store} {x : Bits}
    (hni : n ≤ i) : below n s (set s i x) := by
  intro k hk
  have hki : k ≠ i := by omega
  simp [set, hki]

end Matching.Adversary.Run
