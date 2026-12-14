import AdvTreeMove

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
