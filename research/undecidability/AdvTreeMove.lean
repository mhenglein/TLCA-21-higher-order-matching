import AdvRun

/-! # Queue operations for moving and copying trees -/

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

/-! Copy a word to two queues or drain it. All other queues are preserved. -/
namespace Matching.Adversary.Run

open Source

def other3 (i j k : Nat) (s t : Store) : Prop :=
  ∀ m, m ≠ i → m ≠ j → m ≠ k → t m = s m

theorem fork_step_false {i j k : Nat} {s : Store} {x : Bits}
    (hi : s i = false :: x) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Exec (forkStep i j k) s
      (set (set (set s i x) j (s j ++ [false])) k (s k ++ [false])) := by
  change Exec (.seq (.get i false) (.seq (.put j false) (.put k false))) s _ ∨ _
  apply Or.inl
  refine ⟨set s i x, ⟨x, hi, rfl⟩, ?_⟩
  change Exec (.seq (.put j false) (.put k false)) (set s i x) _
  refine ⟨set (set s i x) j ((set s i x) j ++ [false]), ?_, ?_⟩
  · change set (set s i x) j ((set s i x) j ++ [false]) =
      set (set s i x) j ((set s i x) j ++ [false])
    rfl
  · simp only [Exec]
    rw [set_ne s hij x]
    rw [set_ne (set s i x) hjk (s j ++ [false])]
    rw [set_ne s hik x]

theorem fork_step_true {i j k : Nat} {s : Store} {x : Bits}
    (hi : s i = true :: x) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Exec (forkStep i j k) s
      (set (set (set s i x) j (s j ++ [true])) k (s k ++ [true])) := by
  change Exec (.seq (.get i false) (.seq (.put j false) (.put k false))) s _ ∨ _
  apply Or.inr
  refine ⟨set s i x, ⟨x, hi, rfl⟩, ?_⟩
  change Exec (.seq (.put j true) (.put k true)) (set s i x) _
  refine ⟨set (set s i x) j ((set s i x) j ++ [true]), ?_, ?_⟩
  · change set (set s i x) j ((set s i x) j ++ [true]) =
      set (set s i x) j ((set s i x) j ++ [true])
    rfl
  · simp only [Exec]
    rw [set_ne s hij x]
    rw [set_ne (set s i x) hjk (s j ++ [true])]
    rw [set_ne s hik x]

theorem fork_path_shape {i j k : Nat} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {s t : Store}
    (h : Path (Exec (forkStep i j k)) s t) :
    ∃ p r, s i = p ++ r ∧ t i = r ∧ t j = s j ++ p ∧
      t k = s k ++ p ∧ other3 i j k s t := by
  induction h with
  | @stop z =>
      refine ⟨[], z i, by simp, rfl, by simp, by simp, ?_⟩
      intro m hmi hmj hmk
      rfl
  | @next s u t hstep hrest ih =>
      rcases ih with ⟨p,r,e,rui,ruj,ruk,ruo⟩
      cases hstep with
      | inl hstep =>
          rcases hstep with ⟨v,hget,hputs⟩
          rcases hget with ⟨x,hget,hvx⟩
          change Exec (.seq (.put j false) (.put k false)) v u at hputs
          rcases hputs with ⟨w,hputj,hputk⟩
          change u = set w k (w k ++ [false]) at hputk
          change w = set v j (v j ++ [false]) at hputj
          have hw : w = set (set s i x) j (s j ++ [false]) := by
            calc
              w = set v j (v j ++ [false]) := hputj
              _ = set (set s i x) j (s j ++ [false]) := by
                rw [hvx, set_ne s hij x]
          have hu : u = set (set (set s i x) j (s j ++ [false])) k
              (s k ++ [false]) := by
            calc
              u = set w k (w k ++ [false]) := hputk
              _ = set (set (set s i x) j (s j ++ [false])) k
                  (s k ++ [false]) := by
                rw [hw, set_ne (set s i x) hjk (s j ++ [false]),
                  set_ne s hik x]
          have hui : u i = x := by
            rw [hu, set_ne _ (Ne.symm hik), set_ne _ (Ne.symm hij)]
            simp [set]
          have huj : u j = s j ++ [false] := by
            rw [hu, set_ne _ (Ne.symm hjk), set_same]
          have huk : u k = s k ++ [false] := by
            rw [hu, set_same]
          have htj : t j = s j ++ (false :: p) := by
            rw [ruj, huj]
            simp
          have htk : t k = s k ++ (false :: p) := by
            rw [ruk, huk]
            simp
          refine ⟨false :: p,r,?_,rui,htj,htk,?_⟩
          · rw [hget, ← hui, e]
            simp
          · intro m hmi hmj hmk
            calc
              t m = u m := ruo m hmi hmj hmk
              _ = s m := by
                rw [hu, set_ne _ (Ne.symm hmk), set_ne _ (Ne.symm hmj),
                  set_ne _ (Ne.symm hmi)]

      | inr hstep =>
          rcases hstep with ⟨v,hget,hputs⟩
          rcases hget with ⟨x,hget,hvx⟩
          change Exec (.seq (.put j true) (.put k true)) v u at hputs
          rcases hputs with ⟨w,hputj,hputk⟩
          change u = set w k (w k ++ [true]) at hputk
          change w = set v j (v j ++ [true]) at hputj
          have hw : w = set (set s i x) j (s j ++ [true]) := by
            calc
              w = set v j (v j ++ [true]) := hputj
              _ = set (set s i x) j (s j ++ [true]) := by
                rw [hvx, set_ne s hij x]
          have hu : u = set (set (set s i x) j (s j ++ [true])) k
              (s k ++ [true]) := by
            calc
              u = set w k (w k ++ [true]) := hputk
              _ = set (set (set s i x) j (s j ++ [true])) k
                  (s k ++ [true]) := by
                rw [hw, set_ne (set s i x) hjk (s j ++ [true]),
                  set_ne s hik x]
          have hui : u i = x := by
            rw [hu, set_ne _ (Ne.symm hik), set_ne _ (Ne.symm hij)]
            simp [set]
          have huj : u j = s j ++ [true] := by
            rw [hu, set_ne _ (Ne.symm hjk), set_same]
          have huk : u k = s k ++ [true] := by
            rw [hu, set_same]
          have htj : t j = s j ++ (true :: p) := by
            rw [ruj, huj]
            simp
          have htk : t k = s k ++ (true :: p) := by
            rw [ruk, huk]
            simp
          refine ⟨true :: p,r,?_,rui,htj,htk,?_⟩
          · rw [hget, ← hui, e]
            simp
          · intro m hmi hmj hmk
            calc
              t m = u m := ruo m hmi hmj hmk
              _ = s m := by
                rw [hu, set_ne _ (Ne.symm hmk), set_ne _ (Ne.symm hmj),
                  set_ne _ (Ne.symm hmi)]

theorem fork_path {i j k : Nat} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (s : Store) (x y z : Bits)
    (hs : s i = x) (hj : s j = y) (hk : s k = z) :
    Path (Exec (forkStep i j k)) s
      (set (set (set s i []) j (y ++ x)) k (z ++ x)) := by
  induction x generalizing s y z with
  | nil =>
      have htarget : set (set (set s i []) j (y ++ [])) k (z ++ []) = s := by
        funext m
        by_cases hmi : m = i
        · subst m
          simp [set, hs, hij, hik]
        · by_cases hmj : m = j
          · subst m
            simp [set, hj, hjk]
          · by_cases hmk : m = k
            · subst m
              simp [set, hk]
            · simp [set, hmi, hmj, hmk]
      rw [htarget]
      exact Path.stop
  | cons b x ih =>
      let u := set (set (set s i x) j (y ++ [b])) k (z ++ [b])
      have hstep : Exec (forkStep i j k) s u := by
        cases b with
        | false =>
            simpa [u, hj, hk] using
              (fork_step_false (s := s) (x := x) hs hij hik hjk)
        | true =>
            simpa [u, hj, hk] using
              (fork_step_true (s := s) (x := x) hs hij hik hjk)
      have hui : u i = x := by
        unfold u
        simp [set, hij, hik]
      have huj : u j = y ++ [b] := by
        unfold u
        simp [set, hjk]
      have huk : u k = z ++ [b] := by
        unfold u
        simp [set]
      have htail := ih u (y := y ++ [b]) (z := z ++ [b]) hui huj huk
      have htarget :
          set (set (set u i []) j ((y ++ [b]) ++ x)) k ((z ++ [b]) ++ x) =
            set (set (set s i []) j (y ++ [b] ++ x)) k (z ++ [b] ++ x) := by
        funext m
        by_cases hmi : m = i
        · subst m
          simp [u, set, hij, hik]
        · by_cases hmj : m = j
          · subst m
            simp [set, hjk]
          · by_cases hmk : m = k
            · subst m
              simp [set]
            · simp [u, set, hmi, hmj, hmk]
      have hpath := Path.next hstep htail
      rw [htarget] at hpath
      simpa [List.append_assoc] using hpath

theorem fork_iff {i j k : Nat} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {s t : Store} :
    Exec (fork i j k) s t ↔
      ∃ y z, s j = y ∧ s k = z ∧
        t = set (set (set s i []) j (y ++ s i)) k (z ++ s i) := by
  constructor
  · rintro ⟨u,hpath,hempty⟩
    rcases hempty with ⟨hr,rfl⟩
    have hshape := fork_path_shape hij hik hjk hpath
    rcases hshape with ⟨p,r,e,uri,urj,urk,other⟩
    have hr0 : r = [] := uri.symm.trans hr
    subst r
    refine ⟨s j, s k, rfl, rfl, ?_⟩
    have hsp : p = s i := by simpa [hr] using e.symm
    subst p
    funext m
    by_cases hmi : m = i
    · subst m
      simp [set, hij, hik, hr]
    · by_cases hmj : m = j
      · subst m
        rw [set_ne _ (Ne.symm hjk), set_same]
        exact urj
      · by_cases hmk : m = k
        · subst m
          rw [set_same]
          exact urk
        · rw [set_ne _ (Ne.symm hmk), set_ne _ (Ne.symm hmj),
            set_ne _ (Ne.symm hmi)]
          exact other m hmi hmj hmk
  · rintro ⟨y,z,hy,hz,rfl⟩
    refine ⟨set (set (set s i []) j (y ++ s i)) k (z ++ s i), ?_, ?_⟩
    · exact fork_path hij hik hjk s (s i) y z rfl hy hz
    · change (set (set (set s i []) j (y ++ s i)) k (z ++ s i)) i = [] ∧ _
      refine ⟨?_, rfl⟩
      simp [set, hij, hik]

theorem drain_path_shape {i : Nat} {s t : Store}
    (h : Path (Exec (drainStep i)) s t) :
    ∃ p r, s i = p ++ r ∧ t i = r ∧
      (∀ m, m ≠ i → t m = s m) := by
  induction h with
  | @stop z =>
      refine ⟨[], z i, by simp, rfl, ?_⟩
      intro m hmi
      rfl
  | @next s u t hstep hrest ih =>
      rcases ih with ⟨p,r,e,rui,ruo⟩
      cases hstep with
      | inl hget =>
          rcases hget with ⟨x,hget,hux⟩
          have hui : u i = x := by
            rw [hux, set_same]
          refine ⟨false :: p,r,?_,rui,?_⟩
          · rw [hget, ← hui, e]
            simp
          · intro m hmi
            calc
              t m = u m := ruo m hmi
              _ = s m := by rw [hux, set_ne _ (Ne.symm hmi)]
      | inr hget =>
          rcases hget with ⟨x,hget,hux⟩
          have hui : u i = x := by
            rw [hux, set_same]
          refine ⟨true :: p,r,?_,rui,?_⟩
          · rw [hget, ← hui, e]
            simp
          · intro m hmi
            calc
              t m = u m := ruo m hmi
              _ = s m := by rw [hux, set_ne _ (Ne.symm hmi)]

theorem drain_path {i : Nat} (s : Store) (x : Bits) (hs : s i = x) :
    Path (Exec (drainStep i)) s (set s i []) := by
  induction x generalizing s with
  | nil =>
      have htarget : set s i [] = s := by
        funext m
        by_cases hmi : m = i
        · subst m
          simp [set, hs]
        · simp [set, hmi]
      rw [htarget]
      exact Path.stop
  | cons b x ih =>
      let u := set s i x
      have hstep : Exec (drainStep i) s u := by
        cases b with
        | false =>
            change Exec (.get i false) s u ∨ Exec (.get i true) s u
            apply Or.inl
            exact ⟨x, hs, rfl⟩
        | true =>
            change Exec (.get i false) s u ∨ Exec (.get i true) s u
            apply Or.inr
            exact ⟨x, hs, rfl⟩
      have htail := ih u (by simp [u, set])
      have hpath := Path.next hstep htail
      have hu_empty : set u i [] = set s i [] := by
        funext m
        by_cases hmi : m = i
        · subst m
          simp [u, set]
        · simp [u, set, hmi]
      rw [hu_empty] at hpath
      exact hpath

theorem drain_iff {i : Nat} {s t : Store} :
    Exec (drain i) s t ↔ t = set s i [] := by
  constructor
  · rintro ⟨u,hpath,hempty⟩
    rcases hempty with ⟨hr,rfl⟩
    have hshape := drain_path_shape hpath
    rcases hshape with ⟨p,r,e,uri,other⟩
    have hr0 : r = [] := uri.symm.trans hr
    subst r
    funext m
    by_cases hmi : m = i
    · subst m
      simp [set, hr]
    · rw [set_ne _ (Ne.symm hmi)]
      exact other m hmi
  · intro ht
    subst t
    refine ⟨set s i [], drain_path s (s i) rfl, ?_⟩
    change (set s i []) i = [] ∧ _
    exact ⟨by simp [set], rfl⟩

end Matching.Adversary.Run
