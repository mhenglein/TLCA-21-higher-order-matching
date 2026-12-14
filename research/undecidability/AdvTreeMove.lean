import AdvRun

namespace Matching.Adversary.Run

open Source

/-! Basic register invariants and queue-transfer commands.  A transfer is
    destructive at its source and appends the source word at a blank target. -/

def below (n : Nat) (s t : Store) : Prop :=
  ∀ i, i < n → t i = s i

def moveStep (i j : Nat) : Multi :=
  .alt (.seq (.get i false) (.put j false))
    (.seq (.get i true) (.put j true))

def move (i j : Nat) : Multi :=
  .seq (.star (moveStep i j)) (.empty i)

def forkStep (i j k : Nat) : Multi :=
  .alt
    (.seq (.get i false) (.seq (.put j false) (.put k false)))
    (.seq (.get i true) (.seq (.put j true) (.put k true)))

def fork (i j k : Nat) : Multi :=
  .seq (.star (forkStep i j k)) (.empty i)

def drainStep (i : Nat) : Multi := .alt (.get i false) (.get i true)

def drain (i : Nat) : Multi := .seq (.star (drainStep i)) (.empty i)

theorem set_same (s : Store) (i : Nat) (x : Bits) : set s i x i = x := by
  simp [set]

theorem set_ne (s : Store) {i j : Nat} (h : i ≠ j) (x : Bits) :
    set s i x j = s j := by
  unfold set
  split
  · next e => exact False.elim (h e.symm)
  · rfl

theorem set_set_ne (s : Store) {i j : Nat} (h : i ≠ j) (x y : Bits) :
    set (set s i x) j y = set (set s j y) i x := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [set, h]
  · by_cases hkj : k = j
    · subst k
      simp [set, Ne.symm h]
    · simp [set, hki, hkj]

theorem exec_move_step_false {i j : Nat} {s : Store} {x : Bits}
    (hi : s i = false :: x) (hij : i ≠ j) :
    Exec (moveStep i j) s (set (set s i x) j (s j ++ [false])) := by
  change Exec (.seq (.get i false) (.put j false)) s _ ∨
    Exec (.seq (.get i true) (.put j true)) s _
  apply Or.inl
  refine ⟨set s i x,⟨x,hi,rfl⟩,?_⟩
  change set (set s i x) j (s j ++ [false]) =
    set (set s i x) j ((set s i x) j ++ [false])
  rw [set_ne s hij x]

theorem exec_move_step_true {i j : Nat} {s : Store} {x : Bits}
    (hi : s i = true :: x) (hij : i ≠ j) :
    Exec (moveStep i j) s (set (set s i x) j (s j ++ [true])) := by
  change Exec (.seq (.get i false) (.put j false)) s _ ∨
    Exec (.seq (.get i true) (.put j true)) s _
  apply Or.inr
  refine ⟨set s i x,⟨x,hi,rfl⟩,?_⟩
  change set (set s i x) j (s j ++ [true]) =
    set (set s i x) j ((set s i x) j ++ [true])
  rw [set_ne s hij x]

def other (i j : Nat) (s t : Store) : Prop :=
  ∀ k, k ≠ i → k ≠ j → t k = s k

theorem move_path_shape {i j : Nat} (hij : i ≠ j) {s t : Store}
    (h : Path (Exec (moveStep i j)) s t) :
    ∃ p r, s i = p ++ r ∧ t i = r ∧ t j = s j ++ p ∧ other i j s t := by
  induction h with
  | @stop z =>
      refine ⟨[],z i,by simp,rfl,by simp,?_⟩
      intro k hki hkj
      rfl
  | @next s u t hstep hrest ih =>
      rcases ih with ⟨p,r,e,rui,ruj,ruo⟩
      cases hstep with
      | inl hstep =>
          rcases hstep with ⟨v,hget,hput⟩
          rcases hget with ⟨x,hget,hvx⟩
          change u = set v j (v j ++ [false]) at hput
          have hput' : u = set (set s i x) j (s j ++ [false]) := by
            calc
              u = set v j (v j ++ [false]) := hput
              _ = set (set s i x) j (s j ++ [false]) := by
                rw [hvx, set_ne s hij x]
          have hui : u i = x := by
            rw [hput', set_ne _ (Ne.symm hij)]
            simp [set]
          have huj : u j = s j ++ [false] := by
            rw [hput', set_same]
          have htj : t j = s j ++ (false :: p) := by
            rw [ruj, huj]
            simp
          refine ⟨false :: p,r,?_,rui,htj,?_⟩
          · rw [hget, ← hui, e]
            simp
          · intro k hki hkj
            calc
              t k = u k := ruo k hki hkj
              _ = s k := by
                rw [hput', set_ne _ (Ne.symm hkj), set_ne _ (Ne.symm hki)]
      | inr hstep =>
          rcases hstep with ⟨v,hget,hput⟩
          rcases hget with ⟨x,hget,hvx⟩
          change u = set v j (v j ++ [true]) at hput
          have hput' : u = set (set s i x) j (s j ++ [true]) := by
            calc
              u = set v j (v j ++ [true]) := hput
              _ = set (set s i x) j (s j ++ [true]) := by
                rw [hvx, set_ne s hij x]
          have hui : u i = x := by
            rw [hput', set_ne _ (Ne.symm hij)]
            simp [set]
          have huj : u j = s j ++ [true] := by
            rw [hput', set_same]
          have htj : t j = s j ++ (true :: p) := by
            rw [ruj, huj]
            simp
          refine ⟨true :: p,r,?_,rui,htj,?_⟩
          · rw [hget, ← hui, e]
            simp
          · intro k hki hkj
            calc
              t k = u k := ruo k hki hkj
              _ = s k := by
                rw [hput', set_ne _ (Ne.symm hkj), set_ne _ (Ne.symm hki)]

theorem move_path {i j : Nat} (hij : i ≠ j) (s : Store) (x y : Bits)
    (hs : s i = x) (hj : s j = y) :
    Path (Exec (moveStep i j)) s (set (set s i []) j (y ++ x)) := by
  induction x generalizing s y with
  | nil =>
      have htarget : set (set s i []) j (y ++ []) = s := by
        funext k
        by_cases hki : k = i
        · subst k
          simp [set, hs, hij]
        · by_cases hkj : k = j
          · subst k
            simp [set, hj]
          · simp [set, hki, hkj]
      rw [htarget]
      exact Path.stop
  | cons b x ih =>
      let u := set (set s i x) j (y ++ [b])
      have hstep : Exec (moveStep i j) s u := by
        cases b with
        | false =>
            simpa [u, hj] using (exec_move_step_false (s := s) (x := x) hs hij :
              Exec (moveStep i j) s (set (set s i x) j (s j ++ [false])))
        | true =>
            simpa [u, hj] using (exec_move_step_true (s := s) (x := x) hs hij :
              Exec (moveStep i j) s (set (set s i x) j (s j ++ [true])))
      have hui : u i = x := by
        unfold u
        simp [set, hij]
      have huj : u j = y ++ [b] := by
        unfold u
        simp [set]
      have htail := ih u (y := y ++ [b]) hui huj
      have htarget :
          set (set u i []) j ((y ++ [b]) ++ x) =
            set (set s i []) j (y ++ [b] ++ x) := by
        funext k
        by_cases hki : k = i
        · subst k
          simp [u, set, hij]
        · by_cases hkj : k = j
          · subst k
            simp [set]
          · simp [u, set, hki, hkj]
      have hpath := Path.next hstep htail
      rw [htarget] at hpath
      simpa [List.append_assoc] using hpath

theorem move_iff {i j : Nat} (hij : i ≠ j) {s t : Store} :
    Exec (move i j) s t ↔
      ∃ y, s j = y ∧ t = set (set s i []) j (y ++ s i) := by
  constructor
  · rintro ⟨u,hpath,hempty⟩
    rcases hempty with ⟨hr,rfl⟩
    have hshape := move_path_shape hij hpath
    rcases hshape with ⟨p,r,e,uri,urj,other⟩
    have hr0 : r = [] := by exact uri.symm.trans hr
    subst r
    refine ⟨s j, rfl, ?_⟩
    have hsp : p = s i := by simpa [hr] using e.symm
    subst p
    funext k
    by_cases hki : k = i
    · subst k
      simp [set, hij, hr]
    · by_cases hkj : k = j
      · subst k
        rw [set_same]
        exact urj
      · rw [set_ne _ (Ne.symm hkj), set_ne _ (Ne.symm hki)]
        exact other k hki hkj
  · rintro ⟨y,hy,rfl⟩
    refine ⟨set (set s i []) j (y ++ s i),?_ ,?_⟩
    · exact move_path hij s (s i) y rfl hy
    · change (set (set s i []) j (y ++ s i)) i = [] ∧ _
      refine ⟨?_, rfl⟩
      simp [set, hij]

end Matching.Adversary.Run
