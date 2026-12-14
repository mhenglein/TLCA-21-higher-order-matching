import AdvTreeEscape

/-! # Implementing operations and program states -/

/-! Compile at a chosen register. The other registers above it start blank. -/
namespace Matching.Adversary.Run

open Source

def splitKeep (n : Nat) : Multi :=
  .seq (copyUntilFalse n (n + 1))
    (.seq (move n (n + 2)) (stripEscape (n + 1) n))

def fstAt (n : Nat) : Multi := .seq (splitKeep n) (drain (n + 2))

def sndAt (n : Nat) : Multi :=
  .seq (splitKeep n)
    (.seq (stripEscape (n + 2) (n + 3))
      (.seq (drain n) (move (n + 3) n)))

def nonemptyAt (i : Nat) : Multi :=
  .alt (.get i false) (.get i true)

def isNodeAt (n : Nat) : Multi :=
  .seq (fork n (n + 1) (n + 2))
    (.seq (nonemptyAt (n + 1))
      (.seq (move (n + 2) n) (drain (n + 1))))

def isNilAt (n : Nat) : Multi := .empty n

def eraseAt (n : Nat) : Multi := drain n

def compileAt : Nat → Prog → Multi
  | _, .id => .skip
  | n, .erase => eraseAt n
  | n, .fst => fstAt n
  | n, .snd => sndAt n
  | n, .isNil => isNilAt n
  | n, .isNode => isNodeAt n
  | n, .pair p q =>
      .seq (fork n (n + 1) (n + 2))
        (.seq (compileAt (n + 2) q)
          (.seq (move (n + 2) n)
            (.seq (compileAt (n + 1) p)
              (.seq (move n (n + 2))
                (.seq (encodeRaw (n + 1) n)
                  (.seq (.put n false) (encodeRaw (n + 2) n)))))))
  | n, .seq p q => .seq (compileAt n p) (compileAt n q)
  | n, .alt p q => .alt (compileAt n p) (compileAt n q)
  | n, .star p => .star (compileAt n p)

def blankAbove (n : Nat) (s : Store) : Prop :=
  ∀ i, n < i → s i = []

theorem store_eq_of_active {n : Nat} {s t : Store}
    (hbelow : below n s t) (hn : s n = t n)
    (hs : blankAbove n s) (ht : blankAbove n t) : s = t := by
  funext i
  by_cases hlt : i < n
  · exact (hbelow i hlt).symm
  · by_cases heq : i = n
    · subst i
      exact hn
    · have hgt : n < i := by omega
      exact (hs i hgt).trans (ht i hgt).symm

theorem splitKeep_iff {n : Nat} {s t : Store} {u v : Tree}
    (hsn : s n = bits (.node u v))
    (habove : blankAbove n s) :
    Exec (splitKeep n) s t ↔
      t = set (set (set s n (bits u)) (n + 1) []) (n + 2) (escape (bits v)) := by
  constructor
  · rintro ⟨s1,hcopy,hrest⟩
    have hnode : s n = escape (bits u) ++ [false] ++ escape (bits v) := by
      simpa [bits, frame, List.append_assoc] using hsn
    have hc := (copy_until_false_iff (i := n) (j := n + 1)
      (by omega) (s := s) (t := s1) (a := bits u) (b := bits v) hnode).mp hcopy
    rcases hc with ⟨y,hy,hs1⟩
    have hy0 : y = [] := hy.symm.trans (habove (n + 1) (by omega))
    subst y
    rcases hrest with ⟨s2,hmove,hstrip⟩
    have hs1high : s1 (n + 2) = [] := by
      calc
        s1 (n + 2) = s (n + 2) := by rw [hs1]; simp [set]
        _ = [] := habove (n + 2) (by omega)
    have hm := (move_iff (i := n) (j := n + 2) (by omega)).mp hmove
    rcases hm with ⟨z,hz,hs2⟩
    have hz0 : z = [] := by
      have : s1 (n + 2) = z := hz
      exact this.symm.trans hs1high
    subst z
    have hs2left : s2 (n + 1) = escape (bits u) := by
      rw [hs2, hs1, hy0]
      simp [set]
    have hst := (strip_iff (i := n + 1) (j := n)
      (by omega) (s := s2) (t := t) (a := bits u) hs2left).mp hstrip
    rcases hst with ⟨w,hw,htarget⟩
    have hw0 : w = [] := by
      have : s2 n = w := hw
      rw [hs2] at this
      simpa [set] using this
    subst w
    rw [htarget]
    have hs2n2 : s2 (n + 2) = escape (bits v) := by
      rw [hs2]
      have hs0high : s (n + 2) = [] := habove (n + 2) (by omega)
      simp [set, hs1, hs0high]
    funext i
    by_cases hi : i = n
    · subst i
      simp [set, hw0]
    · by_cases hi1 : i = n + 1
      · subst i
        simp [set]
      · by_cases hi2 : i = n + 2
        · subst i
          simp [set, hs2n2]
        · simp [set, hs2, hs1, hi, hi1, hi2]
  · intro ht
    subst t
    have hnode : s n = escape (bits u) ++ [false] ++ escape (bits v) := by
      simpa [bits, frame, List.append_assoc] using hsn
    have hy0 : s (n + 1) = [] := habove (n + 1) (by omega)
    have hcopy : Exec (copyUntilFalse n (n + 1)) s
        (set (set s n (escape (bits v))) (n + 1) (escape (bits u))) := by
      apply (copy_until_false_iff (i := n) (j := n + 1) (by omega)
        (s := s) (t := _) (a := bits u) (b := bits v) hnode).mpr
      exact ⟨s (n + 1), rfl, by simp [hy0]⟩
    have hmove : Exec (move n (n + 2))
        (set (set s n (escape (bits v))) (n + 1) (escape (bits u)))
        (set (set (set s n []) (n + 1) (escape (bits u))) (n + 2)
          (escape (bits v))) := by
      apply (move_iff (i := n) (j := n + 2) (by omega)).mpr
      refine ⟨[], ?_, ?_⟩
      · simpa [set] using habove (n + 2) (by omega)
      · funext i
        by_cases hi : i = n
        · subst i; simp [set]
        · by_cases hi1 : i = n + 1
          · subst i; simp [set]
          · simp [set, hi, hi1]
    have hstrip : Exec (stripEscape (n + 1) n)
        (set (set (set s n []) (n + 1) (escape (bits u))) (n + 2)
          (escape (bits v)))
        (set (set (set s n (bits u)) (n + 1) []) (n + 2)
          (escape (bits v))) := by
      apply (strip_iff (i := n + 1) (j := n) (by omega)
        (s := _) (t := _) (a := bits u) (by simp [set])).mpr
      refine ⟨[], by simp [set], ?_⟩
      funext i
      by_cases hi : i = n
      · subst i; simp [set]
      · by_cases hi1 : i = n + 1
        · subst i; simp [set]
        · simp [set, hi, hi1]
    exact ⟨_, hcopy, ⟨_, hmove, hstrip⟩⟩

theorem bits_eq_nil_iff {x : Tree} : bits x = [] ↔ x = .nil := by
  cases x with
  | nil => simp [bits]
  | node u v => simp [bits, frame]

theorem fstAt_iff {n : Nat} {s t : Store} {u v : Tree}
    (hsn : s n = bits (.node u v))
    (habove : blankAbove n s) :
    Exec (fstAt n) s t ↔
      t = set (set s n (bits u)) (n + 1) [] := by
  let skeep := set (set (set s n (bits u)) (n + 1) [])
    (n + 2) (escape (bits v))
  have hdrop : set skeep (n + 2) [] =
      set (set s n (bits u)) (n + 1) [] := by
    funext i
    by_cases hi : i = n
    · subst i; simp [skeep, set]
    · by_cases hi1 : i = n + 1
      · subst i; simp [skeep, set]
      · by_cases hi2 : i = n + 2
        · subst i
          have hhigh : s (n + 2) = [] := habove (n + 2) (by omega)
          simp [skeep, set, hhigh]
        · simp [skeep, set, hi, hi1, hi2]
  constructor
  · rintro ⟨u1,hkeep,hdrain⟩
    have hk := (splitKeep_iff (s := s) (t := u1) hsn habove).mp hkeep
    have hd := (drain_iff (s := u1) (t := t)).mp hdrain
    rw [hk] at hd
    calc
      t = set skeep (n + 2) [] := hd
      _ = set (set s n (bits u)) (n + 1) [] := hdrop
  · intro ht
    subst t
    have hk : Exec (splitKeep n) s skeep :=
      (splitKeep_iff (s := s) (t := skeep) hsn habove).mpr rfl
    refine ⟨skeep, hk, ?_⟩
    apply (drain_iff (s := skeep) (t := _)).mpr
    exact hdrop.symm

theorem sndAt_iff {n : Nat} {s t : Store} {u v : Tree}
    (hsn : s n = bits (.node u v))
    (habove : blankAbove n s) :
    Exec (sndAt n) s t ↔
      t = set (set s n (bits v)) (n + 1) [] := by
  let skeep := set (set (set s n (bits u)) (n + 1) [])
    (n + 2) (escape (bits v))
  let sstrip := set (set skeep (n + 2) []) (n + 3) (bits v)
  let smove := set (set sstrip (n + 3) []) n (bits v)
  have hkeep_n : skeep n = bits u := by simp [skeep, set]
  have hkeep_n2 : skeep (n + 2) = escape (bits v) := by
    simp [skeep, set]
  have hkeep_n3 : skeep (n + 3) = [] := by
    have hh : s (n + 3) = [] := habove (n + 3) (by omega)
    simp [skeep, set, hh]
  have hstrip : Exec (stripEscape (n + 2) (n + 3)) skeep sstrip := by
    apply (strip_iff (i := n + 2) (j := n + 3) (by omega)
      (s := skeep) (t := sstrip) (a := bits v) hkeep_n2).mpr
    refine ⟨skeep (n + 3), rfl, ?_⟩
    simp [sstrip, hkeep_n3]
  have hstrip_n : sstrip n = bits u := by
    simp [sstrip, skeep, set]
  have hdrain : Exec (drain n) sstrip (set sstrip n []) :=
    (drain_iff (s := sstrip) (t := set sstrip n [])).mpr rfl
  have hsstrip_n3 : sstrip (n + 3) = bits v := by
    simp [sstrip, set]
  have hmove : Exec (move (n + 3) n) (set sstrip n []) smove := by
    apply (move_iff (i := n + 3) (j := n) (by omega)).mpr
    refine ⟨(set sstrip n []) n, ?_, ?_⟩
    · rfl
    · funext i
      by_cases hi : i = n
      · subst i
        simp [smove, set, hsstrip_n3]
      · by_cases hi3 : i = n + 3
        · subst i
          simp [smove, set]
        · simp [smove, set, hi, hi3]
  have hfinal : smove = set (set s n (bits v)) (n + 1) [] := by
    funext i
    by_cases hi : i = n
    · subst i; simp [smove, sstrip, skeep, set]
    · by_cases hi1 : i = n + 1
      · subst i; simp [smove, sstrip, skeep, set]
      · by_cases hi3 : i = n + 3
        · subst i
          have hh : s (n + 3) = [] := habove (n + 3) (by omega)
          simp [smove, sstrip, skeep, set, hh]
        · by_cases hi2 : i = n + 2
          · subst i
            have hh : s (n + 2) = [] := habove (n + 2) (by omega)
            simp [smove, sstrip, skeep, set, hh]
          · simp [smove, sstrip, skeep, set, hi, hi1, hi2, hi3]
  constructor
  · intro h
    change (∃ b, Exec (splitKeep n) s b ∧
      Exec (.seq (stripEscape (n + 2) (n + 3))
        (.seq (drain n) (move (n + 3) n))) b t) at h
    rcases h with ⟨b,hkeep,hrest⟩
    change (∃ c, Exec (stripEscape (n + 2) (n + 3)) b c ∧
      Exec (.seq (drain n) (move (n + 3) n)) c t) at hrest
    rcases hrest with ⟨c,hstr,hrest⟩
    change (∃ d, Exec (drain n) c d ∧ Exec (move (n + 3) n) d t) at hrest
    rcases hrest with ⟨d,hdr,hmv⟩
    have hk := (splitKeep_iff (s := s) (t := b) hsn habove).mp hkeep
    have hs := (strip_iff (i := n + 2) (j := n + 3) (by omega)
      (s := b) (t := c) (a := bits v) (by rw [hk]; simp [set])).mp hstr
    have hd := (drain_iff (s := c) (t := d)).mp hdr
    have hm := (move_iff (i := n + 3) (j := n) (by omega)
      (s := d) (t := t)).mp hmv
    rcases hs with ⟨w,hw,hc⟩
    rcases hm with ⟨z,hz,htarget⟩
    have hz' : z = d n := hz.symm
    subst z
    have hdn : d n = [] := by rw [hd]; simp [set]
    have hw' : w = [] := by
      rw [hk] at hw
      have hh : s (n + 3) = [] := habove (n + 3) (by omega)
      simpa [set, hh] using hw.symm
    subst w
    rw [htarget]
    rw [hdn] at htarget
    funext i
    by_cases hi : i = n
    · subst i
      have hh : s (n + 3) = [] := habove (n + 3) (by omega)
      simp [set, hd, hc, hk, hh]
    · by_cases hi1 : i = n + 1
      · subst i
        simp [set, hd, hc, hk]
      · by_cases hi2 : i = n + 2
        · subst i
          have hh : s (n + 2) = [] := habove (n + 2) (by omega)
          simp [set, hd, hc, hk, hh]
        · by_cases hi3 : i = n + 3
          · subst i
            have hh : s (n + 3) = [] := habove (n + 3) (by omega)
            simp [set, hh]
          · simp [set, hd, hc, hk, hi, hi1, hi2, hi3]
  · intro ht
    subst t
    change (∃ b, Exec (splitKeep n) s b ∧
      Exec (.seq (stripEscape (n + 2) (n + 3))
        (.seq (drain n) (move (n + 3) n))) b
        (set (set s n (bits v)) (n + 1) []))
    refine ⟨skeep, (splitKeep_iff (s := s) (t := skeep) hsn habove).mpr rfl, ?_⟩
    change (∃ c, Exec (stripEscape (n + 2) (n + 3)) skeep c ∧
      Exec (.seq (drain n) (move (n + 3) n)) c
        (set (set s n (bits v)) (n + 1) []))
    refine ⟨sstrip, hstrip, ?_⟩
    change (∃ d, Exec (drain n) sstrip d ∧
      Exec (move (n + 3) n) d (set (set s n (bits v)) (n + 1) []))
    refine ⟨set sstrip n [], hdrain, ?_⟩
    refine ⟨smove, ?_, ?_⟩
    · change Path (Exec (moveStep (n + 3) n)) (set sstrip n []) smove
      rcases hmove with ⟨m,hpath,hempty⟩
      rcases hempty with ⟨_,hms⟩
      subst m
      exact hpath
    · change smove (n + 3) = [] ∧
        set (set s n (bits v)) (n + 1) [] = smove
      refine ⟨?_, hfinal.symm⟩
      simp [smove, set]

theorem nonemptyAt_iff {i : Nat} {s t : Store} :
    Exec (nonemptyAt i) s t ↔
      ∃ b x, s i = b :: x ∧ t = set s i x := by
  constructor
  · intro h
    change Exec (.alt (.get i false) (.get i true)) s t at h
    cases h with
    | inl h =>
        rcases h with ⟨x,hsx,ht⟩
        exact ⟨false,x,hsx,ht⟩
    | inr h =>
        rcases h with ⟨x,hsx,ht⟩
        exact ⟨true,x,hsx,ht⟩
  · rintro ⟨b,x,hsx,ht⟩
    subst t
    cases b with
    | false => exact Or.inl ⟨x,hsx,rfl⟩
    | true => exact Or.inr ⟨x,hsx,rfl⟩

theorem isNodeAt_iff {n : Nat} {s t : Store} {u v : Tree}
    (hsn : s n = bits (.node u v))
    (habove : blankAbove n s) :
    Exec (isNodeAt n) s t ↔ t = s := by
  let sfork := set (set (set s n []) (n + 1) (bits (.node u v)))
    (n + 2) (bits (.node u v))
  have hfork : Exec (fork n (n + 1) (n + 2)) s sfork := by
    apply (fork_iff (i := n) (j := n + 1) (k := n + 2)
      (by omega) (by omega) (by omega)).mpr
    refine ⟨s (n + 1), s (n + 2), rfl, rfl, ?_⟩
    funext i
    by_cases hi0 : i = n
    · subst i; simp [sfork, set]
    · by_cases hi1 : i = n + 1
      · subst i
        have hh : s (n + 1) = [] := habove (n + 1) (by omega)
        simp [sfork, set, hsn, hh]
      · by_cases hi2 : i = n + 2
        · subst i
          have hh : s (n + 2) = [] := habove (n + 2) (by omega)
          simp [sfork, set, hsn, hh]
        · simp [sfork, set, hi0, hi1, hi2]
  have hsfork_n : sfork n = [] := by simp [sfork, set]
  have hsfork_n1 : sfork (n + 1) = bits (.node u v) := by
    simp [sfork, set]
  have hsfork_n2 : sfork (n + 2) = bits (.node u v) := by
    simp [sfork, set]
  have hhead : ∃ b x, bits (.node u v) = b :: x := by
    cases hu : bits u with
    | nil =>
        refine ⟨false, escape (bits v), ?_⟩
        simp [bits, frame, hu, escape]
    | cons b r =>
        refine ⟨true, b :: (escape r ++ [false] ++ escape (bits v)), ?_⟩
        simp [bits, frame, hu, escape, List.append_assoc]
  constructor
  · intro h
    change (∃ a, Exec (fork n (n + 1) (n + 2)) s a ∧
      Exec (.seq (nonemptyAt (n + 1))
        (.seq (move (n + 2) n) (drain (n + 1)))) a t) at h
    rcases h with ⟨a,hf,hrest⟩
    change (∃ b, Exec (nonemptyAt (n + 1)) a b ∧
      Exec (.seq (move (n + 2) n) (drain (n + 1))) b t) at hrest
    rcases hrest with ⟨b,hnon,hrest⟩
    change (∃ c, Exec (move (n + 2) n) b c ∧
      Exec (drain (n + 1)) c t) at hrest
    rcases hrest with ⟨c,hmv,hdr⟩
    have hfk := (fork_iff (i := n) (j := n + 1) (k := n + 2)
      (by omega) (by omega) (by omega)).mp hf
    rcases hfk with ⟨y,z,hy,hz,ha⟩
    have hna := (nonemptyAt_iff (i := n + 1) (s := a) (t := b)).mp hnon
    rcases hna with ⟨bit,r,hahead,hb⟩
    have hmn := (move_iff (i := n + 2) (j := n) (by omega)
      (s := b) (t := c)).mp hmv
    rcases hmn with ⟨w,hw,hc⟩
    have hdn : a n = [] := by
      rw [ha]
      simp [set]
    have hbn : b n = [] := by
      rw [hb]
      simp [set, hdn]
    have hw0 : w = [] := hw.symm.trans hbn
    have hz0 : z = [] := hz.symm.trans (habove (n + 2) (by omega))
    have hcn : c n = bits (.node u v) := by
      rw [hc]
      simp [set, hw0, hb, ha, hz0, hsn]
    have hcn1 : c (n + 1) = r := by
      rw [hc]
      simp [set, hb]
    have hcn2 : c (n + 2) = [] := by
      rw [hc]
      simp [set]
    have hdr' := (drain_iff (s := c) (t := t)).mp hdr
    rw [hdr']
    funext i
    by_cases hi : i < n
    · have hi0 : i ≠ n := by omega
      have hi1 : i ≠ n + 1 := by omega
      have hi2 : i ≠ n + 2 := by omega
      simp [set, hc, hb, ha, hi0, hi1, hi2]
    · by_cases hi0 : i = n
      · subst i
        simpa [set] using hcn.trans hsn.symm
      · by_cases hi1 : i = n + 1
        · subst i
          simpa [set] using (habove (n + 1) (by omega)).symm
        · by_cases hi2 : i = n + 2
          · subst i
            simpa [set, hcn2] using (habove (n + 2) (by omega)).symm
          · have hgt : n < i := by omega
            have hgt1 : n + 1 ≠ i := by omega
            have hgt2 : n + 2 ≠ i := by omega
            simp [set, hc, hb, ha, hi0, hi1, hi2]
  · intro ht
    subst t
    rcases hhead with ⟨bit,r,hshead⟩
    let sb := set sfork (n + 1) r
    let sc := set (set sb (n + 2) []) n (bits (.node u v))
    have hnon : Exec (nonemptyAt (n + 1)) sfork sb := by
      apply (nonemptyAt_iff (i := n + 1) (s := sfork) (t := sb)).mpr
      refine ⟨bit,r,?_,rfl⟩
      rw [hsfork_n1, hshead]
    have hmv : Exec (move (n + 2) n) sb sc := by
      apply (move_iff (i := n + 2) (j := n) (by omega)).mpr
      refine ⟨sb n, ?_, ?_⟩
      · rfl
      · funext i
        have hsbn : sb n = [] := by simp [sb, sfork, set]
        have hsb2 : sb (n + 2) = bits (.node u v) := by
          simp [sb, sfork, set]
        by_cases hi0 : i = n
        · subst i; simp [sc, set, hsbn, hsb2]
        · by_cases hi1 : i = n + 1
          · subst i; simp [sc, set]
          · by_cases hi2 : i = n + 2
            · subst i; simp [sc, set]
            · simp [sc, sb, sfork, set, hi0, hi1, hi2]
    have hdr : Exec (drain (n + 1)) sc s := by
      apply (drain_iff (s := sc) (t := s)).mpr
      funext i
      by_cases hi0 : i = n
      · subst i
        simpa [sc, set] using hsn
      · by_cases hi1 : i = n + 1
        · subst i
          have hh : s (n + 1) = [] := habove (n + 1) (by omega)
          simp [sc, set, hh]
        · by_cases hi2 : i = n + 2
          · subst i
            have hh : s (n + 2) = [] := habove (n + 2) (by omega)
            simp [sc, sb, sfork, set, hh]
          · by_cases hil : i < n
            · simp [sc, sb, sfork, set, hi0, hi1, hi2]
            · simp [sc, sb, sfork, set, hi0, hi1, hi2]
    change (∃ a, Exec (fork n (n + 1) (n + 2)) s a ∧
      Exec (.seq (nonemptyAt (n + 1))
        (.seq (move (n + 2) n) (drain (n + 1)))) a s)
    refine ⟨sfork, hfork, ?_⟩
    change (∃ b, Exec (nonemptyAt (n + 1)) sfork b ∧
      Exec (.seq (move (n + 2) n) (drain (n + 1))) b s)
    refine ⟨sb, hnon, ?_⟩
    change (∃ c, Exec (move (n + 2) n) sb c ∧
      Exec (drain (n + 1)) c s)
    exact ⟨sc, hmv, hdr⟩

end Matching.Adversary.Run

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
