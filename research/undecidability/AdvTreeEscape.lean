import AdvTreeSplit

/-! Decode and encode the escaped words in individual queues. -/
namespace Matching.Adversary.Run

open Source

theorem strip_step_false {i j : Nat} {s : Store} {x : Bits}
    (hi : s i = true :: false :: x) (hij : i ≠ j) :
    Exec (stripStep i j) s (set (set s i x) j (s j ++ [false])) := by
  change Exec (.seq (.get i true)
      (.alt (.seq (.get i false) (.put j false))
        (.seq (.get i true) (.put j true)))) s _
  refine ⟨set s i (false :: x), ⟨false :: x, by simpa using hi, rfl⟩, ?_⟩
  apply Or.inl
  refine ⟨set (set s i (false :: x)) i x,
    ⟨x, by simp [set], rfl⟩, ?_⟩
  change set (set s i x) j (s j ++ [false]) =
    set (set (set s i (false :: x)) i x) j
      ((set (set s i (false :: x)) i x) j ++ [false])
  rw [set_override]
  rw [set_ne s hij x]

theorem strip_step_true {i j : Nat} {s : Store} {x : Bits}
    (hi : s i = true :: true :: x) (hij : i ≠ j) :
    Exec (stripStep i j) s (set (set s i x) j (s j ++ [true])) := by
  change Exec (.seq (.get i true)
      (.alt (.seq (.get i false) (.put j false))
        (.seq (.get i true) (.put j true)))) s _
  refine ⟨set s i (true :: x), ⟨true :: x, by simpa using hi, rfl⟩, ?_⟩
  apply Or.inr
  refine ⟨set (set s i (true :: x)) i x,
    ⟨x, by simp [set], rfl⟩, ?_⟩
  change set (set s i x) j (s j ++ [true]) =
    set (set (set s i (true :: x)) i x) j
      ((set (set s i (true :: x)) i x) j ++ [true])
  rw [set_override]
  rw [set_ne s hij x]

theorem strip_path_shape {i j : Nat} (hij : i ≠ j) {s t : Store}
    (h : Path (Exec (stripStep i j)) s t) :
    ∃ a r, s i = escape a ++ r ∧ t i = r ∧
      t j = s j ++ a ∧ other i j s t := by
  induction h with
  | @stop z =>
      refine ⟨[], z i, by simp [escape], rfl, by simp, ?_⟩
      intro m hmi hmj
      rfl
  | @next s u t hstep hrest ih =>
      rcases ih with ⟨a,r,e,rui,ruj,ruo⟩
      rcases hstep with ⟨v,hget,hreststep⟩
      rcases hget with ⟨x,hget,hvx⟩
      change Exec (.alt (.seq (.get i false) (.put j false))
        (.seq (.get i true) (.put j true))) v u at hreststep
      cases hreststep with
      | inl hchoice =>
          rcases hchoice with ⟨w,hget2,hput⟩
          change u = set w j (w j ++ [false]) at hput
          rcases hget2 with ⟨b,hget2,hvw⟩
          have hxb : x = false :: b := by
            rw [hvx] at hget2
            simpa [set, hij, Ne.symm hij] using hget2
          have hu : u = set (set s i b) j (s j ++ [false]) := by
            calc
              u = set w j (w j ++ [false]) := hput
              _ = set (set v i b) j ((set v i b) j ++ [false]) := by
                rw [hvw]
              _ = set (set s i b) j (s j ++ [false]) := by
                rw [hvx, set_override, set_ne s hij b]
          have hui : u i = b := by
            rw [hu, set_ne _ (Ne.symm hij)]
            simp [set]
          have huj : u j = s j ++ [false] := by
            rw [hu, set_same]
          refine ⟨false :: a,r,?_,rui,?_,?_⟩
          · rw [hget, hxb, ← hui, e]
            rfl
          · rw [ruj, huj]
            simp [List.append_assoc]
          · intro m hmi hmj
            calc
              t m = u m := ruo m hmi hmj
              _ = s m := by rw [hu, set_ne _ (Ne.symm hmj), set_ne _ (Ne.symm hmi)]

      | inr hchoice =>
          rcases hchoice with ⟨w,hget2,hput⟩
          change u = set w j (w j ++ [true]) at hput
          rcases hget2 with ⟨b,hget2,hvw⟩
          have hxb : x = true :: b := by
            rw [hvx] at hget2
            simpa [set, hij, Ne.symm hij] using hget2
          have hu : u = set (set s i b) j (s j ++ [true]) := by
            calc
              u = set w j (w j ++ [true]) := hput
              _ = set (set v i b) j ((set v i b) j ++ [true]) := by
                rw [hvw]
              _ = set (set s i b) j (s j ++ [true]) := by
                rw [hvx, set_override, set_ne s hij b]
          have hui : u i = b := by
            rw [hu, set_ne _ (Ne.symm hij)]
            simp [set]
          have huj : u j = s j ++ [true] := by
            rw [hu, set_same]
          refine ⟨true :: a,r,?_,rui,?_,?_⟩
          · rw [hget, hxb, ← hui, e]
            rfl
          · rw [ruj, huj]
            simp [List.append_assoc]
          · intro m hmi hmj
            calc
              t m = u m := ruo m hmi hmj
              _ = s m := by rw [hu, set_ne _ (Ne.symm hmj), set_ne _ (Ne.symm hmi)]

theorem escape_inj {a c : Bits} (h : escape a = escape c) : a = c := by
  induction a generalizing c with
  | nil =>
      cases c with
      | nil => rfl
      | cons d c => simp [escape] at h
  | cons b a ih =>
      cases c with
      | nil => simp [escape] at h
      | cons d c =>
          have h' : b = d ∧ escape a = escape c := by
            exact List.cons.inj (List.cons.inj h).2
          rcases h' with ⟨rfl,h'⟩
          exact congrArg (List.cons b) (ih h')

theorem strip_path {i j : Nat} (hij : i ≠ j)
    (s : Store) (a y : Bits) (hs : s i = escape a) (hj : s j = y) :
    Path (Exec (stripStep i j)) s
      (set (set s i []) j (y ++ a)) := by
  induction a generalizing s y with
  | nil =>
      have htarget : set (set s i []) j (y ++ []) = s := by
        funext m
        by_cases hmi : m = i
        · subst m
          simp [set, hs, hij, escape]
        · by_cases hmj : m = j
          · subst m
            simp [set, hj]
          · simp [set, hmi, hmj]
      rw [htarget]
      exact Path.stop
  | cons b a ih =>
      let u := set (set s i (escape a)) j (y ++ [b])
      have hstep : Exec (stripStep i j) s u := by
        cases b with
        | false =>
            have hi : s i = true :: false :: escape a := by
              simpa only [escape] using hs
            have h := strip_step_false (s := s) (x := escape a) hi hij
            simpa only [u, hj] using h
        | true =>
            have hi : s i = true :: true :: escape a := by
              simpa only [escape] using hs
            have h := strip_step_true (s := s) (x := escape a) hi hij
            simpa only [u, hj] using h
      have hui : u i = escape a := by
        unfold u
        simp [set, hij]
      have huj : u j = y ++ [b] := by
        unfold u
        simp [set]
      have htail := ih (s := u) (y := y ++ [b]) hui huj
      have htarget :
          set (set u i []) j ((y ++ [b]) ++ a) =
            set (set s i []) j (y ++ (b :: a)) := by
        funext m
        by_cases hmi : m = i
        · subst m
          rw [set_ne _ (Ne.symm hij), set_ne _ (Ne.symm hij)]
          simp [set]
        · by_cases hmj : m = j
          · subst m
            simp [set]
          · simp [u, set, hmi, hmj]
      rw [htarget] at htail
      exact Path.next hstep htail

theorem strip_iff {i j : Nat} (hij : i ≠ j)
    {s t : Store} {a : Bits} (hs : s i = escape a) :
    Exec (stripEscape i j) s t ↔
      ∃ y, s j = y ∧ t = set (set s i []) j (y ++ a) := by
  constructor
  · rintro ⟨u,hpath,hempty⟩
    change Path (Exec (stripStep i j)) s u at hpath
    rcases strip_path_shape hij hpath with ⟨c,r,e,uri,urj,other⟩
    rcases hempty with ⟨hr,rfl⟩
    have hr0 : r = [] := uri.symm.trans hr
    subst r
    have hac : a = c := by
      have hsc : s i = escape c := by simpa [hr0] using e
      exact escape_inj (hs.symm.trans hsc)
    refine ⟨s j, rfl, ?_⟩
    subst c
    funext m
    by_cases hmi : m = i
    · subst m
      rw [hr]
      simp [set, hij]
    · by_cases hmj : m = j
      · subst m
        rw [set_same]
        exact urj
      · rw [set_ne _ (Ne.symm hmj), set_ne _ (Ne.symm hmi)]
        exact other m hmi hmj
  · rintro ⟨y,hy,rfl⟩
    refine ⟨set (set s i []) j (y ++ a), strip_path hij s a y hs hy, ?_⟩
    change (set (set s i []) j (y ++ a)) i = [] ∧ _
    exact ⟨by simp [set, hij], rfl⟩

def encodeStep (i j : Nat) : Multi :=
  .alt
    (.seq (.get i false) (.seq (.put j true) (.put j false)))
    (.seq (.get i true) (.seq (.put j true) (.put j true)))

def encodeRaw (i j : Nat) : Multi :=
  .seq (.star (encodeStep i j)) (.empty i)

theorem encode_step_false {i j : Nat} {s : Store} {x : Bits}
    (hi : s i = false :: x) (hij : i ≠ j) :
    Exec (encodeStep i j) s (set (set s i x) j (s j ++ [true, false])) := by
  change Exec (.seq (.get i false) (.seq (.put j true) (.put j false))) s _ ∨ _
  apply Or.inl
  refine ⟨set s i x, ⟨x, hi, rfl⟩, ?_⟩
  refine ⟨set (set s i x) j ((set s i x) j ++ [true]), ?_, ?_⟩
  · rfl
  · simp only [Exec]
    rw [set_ne s hij x]
    rw [set_same]
    rw [set_override]
    simp [List.append_assoc]

theorem encode_step_true {i j : Nat} {s : Store} {x : Bits}
    (hi : s i = true :: x) (hij : i ≠ j) :
    Exec (encodeStep i j) s (set (set s i x) j (s j ++ [true, true])) := by
  change Exec (.seq (.get i false) (.seq (.put j true) (.put j false))) s _ ∨ _
  apply Or.inr
  refine ⟨set s i x, ⟨x, hi, rfl⟩, ?_⟩
  refine ⟨set (set s i x) j ((set s i x) j ++ [true]), ?_, ?_⟩
  · rfl
  · simp only [Exec]
    rw [set_ne s hij x]
    rw [set_same]
    rw [set_override]
    simp [List.append_assoc]

theorem encode_path_shape {i j : Nat} (hij : i ≠ j) {s t : Store}
    (h : Path (Exec (encodeStep i j)) s t) :
    ∃ a r, s i = a ++ r ∧ t i = r ∧
      t j = s j ++ escape a ∧ other i j s t := by
  induction h with
  | @stop z =>
      refine ⟨[], z i, by simp, rfl, by simp [escape], ?_⟩
      intro m hmi hmj
      rfl
  | @next s u t hstep hrest ih =>
      rcases ih with ⟨a,r,e,rui,ruj,ruo⟩
      cases hstep with
      | inl hstep =>
          rcases hstep with ⟨v,hget,hputs⟩
          rcases hget with ⟨x,hget,hvx⟩
          change Exec (.seq (.put j true) (.put j false)) v u at hputs
          rcases hputs with ⟨w,hput1,hput2⟩
          change w = set v j (v j ++ [true]) at hput1
          change u = set w j (w j ++ [false]) at hput2
          have hu : u = set (set s i x) j (s j ++ [true, false]) := by
            calc
              u = set w j (w j ++ [false]) := hput2
              _ = set (set v j (v j ++ [true])) j
                    ((set v j (v j ++ [true])) j ++ [false]) := by rw [hput1]
              _ = set (set v j (v j ++ [true])) j (v j ++ [true, false]) := by
                    rw [set_same]
                    simp
              _ = set (set s i x) j (s j ++ [true, false]) := by
                rw [hvx, set_override, set_ne s hij x]
          have hui : u i = x := by
            rw [hu, set_ne _ (Ne.symm hij)]
            simp [set]
          have huj : u j = s j ++ [true, false] := by
            rw [hu, set_same]
          refine ⟨false :: a,r,?_,rui,?_,?_⟩
          · rw [hget, ← hui, e]
            rfl
          · rw [ruj, huj]
            simp [escape, List.append_assoc]
          · intro m hmi hmj
            calc
              t m = u m := ruo m hmi hmj
              _ = s m := by rw [hu, set_ne _ (Ne.symm hmj), set_ne _ (Ne.symm hmi)]

      | inr hstep =>
          rcases hstep with ⟨v,hget,hputs⟩
          rcases hget with ⟨x,hget,hvx⟩
          change Exec (.seq (.put j true) (.put j true)) v u at hputs
          rcases hputs with ⟨w,hput1,hput2⟩
          change w = set v j (v j ++ [true]) at hput1
          change u = set w j (w j ++ [true]) at hput2
          have hu : u = set (set s i x) j (s j ++ [true, true]) := by
            calc
              u = set w j (w j ++ [true]) := hput2
              _ = set (set v j (v j ++ [true])) j
                    ((set v j (v j ++ [true])) j ++ [true]) := by rw [hput1]
              _ = set (set v j (v j ++ [true])) j (v j ++ [true, true]) := by
                    rw [set_same]
                    simp
              _ = set (set s i x) j (s j ++ [true, true]) := by
                rw [hvx, set_override, set_ne s hij x]
          have hui : u i = x := by
            rw [hu, set_ne _ (Ne.symm hij)]
            simp [set]
          have huj : u j = s j ++ [true, true] := by
            rw [hu, set_same]
          refine ⟨true :: a,r,?_,rui,?_,?_⟩
          · rw [hget, ← hui, e]
            rfl
          · rw [ruj, huj]
            simp [escape, List.append_assoc]
          · intro m hmi hmj
            calc
              t m = u m := ruo m hmi hmj
              _ = s m := by rw [hu, set_ne _ (Ne.symm hmj), set_ne _ (Ne.symm hmi)]

theorem encode_path {i j : Nat} (hij : i ≠ j)
    (s : Store) (a y : Bits) (hs : s i = a) (hj : s j = y) :
    Path (Exec (encodeStep i j)) s
      (set (set s i []) j (y ++ escape a)) := by
  induction a generalizing s y with
  | nil =>
      have htarget : set (set s i []) j (y ++ escape []) = s := by
        funext m
        by_cases hmi : m = i
        · subst m
          simp [set, hs, hij]
        · by_cases hmj : m = j
          · subst m
            simp [set, hj, escape]
          · simp [set, hmi, hmj]
      rw [htarget]
      exact Path.stop
  | cons b a ih =>
      let u := set (set s i a) j (y ++ [true, b])
      have hstep : Exec (encodeStep i j) s u := by
        cases b with
        | false =>
            have hi : s i = false :: a := hs
            have h := encode_step_false (s := s) (x := a) hi hij
            simpa only [u, hj] using h
        | true =>
            have hi : s i = true :: a := hs
            have h := encode_step_true (s := s) (x := a) hi hij
            simpa only [u, hj] using h
      have hui : u i = a := by
        unfold u
        simp [set, hij]
      have huj : u j = y ++ [true, b] := by
        unfold u
        simp [set]
      have htail := ih (s := u) (y := y ++ [true, b]) hui huj
      have htarget :
          set (set u i []) j ((y ++ [true, b]) ++ escape a) =
            set (set s i []) j (y ++ escape (b :: a)) := by
        funext m
        by_cases hmi : m = i
        · subst m
          rw [set_ne _ (Ne.symm hij), set_ne _ (Ne.symm hij)]
          simp [set]
        · by_cases hmj : m = j
          · subst m
            simp [set, escape, List.append_assoc]
          · simp [u, set, hmi, hmj]
      rw [htarget] at htail
      exact Path.next hstep htail

theorem encode_iff {i j : Nat} (hij : i ≠ j)
    {s t : Store} {a : Bits} (hs : s i = a) :
    Exec (encodeRaw i j) s t ↔
      ∃ y, s j = y ∧ t = set (set s i []) j (y ++ escape a) := by
  constructor
  · rintro ⟨u,hpath,hempty⟩
    change Path (Exec (encodeStep i j)) s u at hpath
    rcases encode_path_shape hij hpath with ⟨c,r,e,uri,urj,other⟩
    rcases hempty with ⟨hr,rfl⟩
    have hr0 : r = [] := uri.symm.trans hr
    subst r
    have hsc : s i = c := by simpa [hr] using e
    have hac : a = c := hs.symm.trans hsc
    refine ⟨s j, rfl, ?_⟩
    funext m
    by_cases hmi : m = i
    · subst m
      rw [set_ne _ (Ne.symm hij), set_same]
      exact hr
    · by_cases hmj : m = j
      · subst m
        rw [set_same]
        rw [← hac] at urj
        exact urj
      · rw [set_ne _ (Ne.symm hmj), set_ne _ (Ne.symm hmi)]
        exact other m hmi hmj
  · rintro ⟨y,hy,rfl⟩
    refine ⟨set (set s i []) j (y ++ escape a), encode_path hij s a y hs hy, ?_⟩
    change (set (set s i []) j (y ++ escape a)) i = [] ∧ _
    exact ⟨by simp [set, hij], rfl⟩

end Matching.Adversary.Run
