import AdvTreeFork

/-! Copy pairs of escaped bits up to their first delimiter. -/
namespace Matching.Adversary.Run

open Source

def pairStep (i j : Nat) : Multi :=
  .seq (.get i true)
    (.seq (.put j true)
      (.alt (.seq (.get i false) (.put j false))
        (.seq (.get i true) (.put j true))))

def copyEscape (i j : Nat) : Multi := .star (pairStep i j)

def copyUntilFalse (i j : Nat) : Multi :=
  .seq (copyEscape i j) (.get i false)

def stripStep (i j : Nat) : Multi :=
  .seq (.get i true)
    (.alt (.seq (.get i false) (.put j false))
      (.seq (.get i true) (.put j true)))

def stripEscape (i j : Nat) : Multi :=
  .seq (.star (stripStep i j)) (.empty i)

theorem set_override (s : Store) (i : Nat) (x y : Bits) :
    set (set s i x) i y = set s i y := by
  funext m
  by_cases hmi : m = i
  · subst m
    simp [set]
  · simp [set, hmi]

theorem set_get_put (s : Store) (i j : Nat) (x : Bits) (b c : Bool)
    (hij : i ≠ j) :
    set (set (set s j (s j ++ [b])) i x) j
        ((set (set s j (s j ++ [b])) i x) j ++ [c]) =
      set (set s i x) j ((set s i x) j ++ [b, c]) := by
  funext m
  by_cases hmi : m = i
  · subst m
    simp [set, hij]
  · by_cases hmj : m = j
    · subst m
      simp [set, hmi]
    · simp [set, hmi, hmj]

theorem pair_step_false {i j : Nat} {s : Store} {x : Bits}
    (hi : s i = true :: false :: x) (hij : i ≠ j) :
    Exec (pairStep i j) s (set (set s i x) j (s j ++ [true, false])) := by
  change Exec (.seq (.get i true)
      (.seq (.put j true)
        (.alt (.seq (.get i false) (.put j false))
          (.seq (.get i true) (.put j true))))) s _
  refine ⟨set s i (false :: x), ⟨false :: x, by simpa using hi, rfl⟩, ?_⟩
  refine ⟨set (set s i (false :: x)) j
      ((set s i (false :: x)) j ++ [true]), ?_, ?_⟩
  · change set (set s i (false :: x)) j ((set s i (false :: x)) j ++ [true]) = _
    rfl
  · change Exec (.alt (.seq (.get i false) (.put j false))
      (.seq (.get i true) (.put j true)))
      (set (set s i (false :: x)) j ((set s i (false :: x)) j ++ [true])) _
    apply Or.inl
    refine ⟨set (set (set s i (false :: x)) j
        ((set s i (false :: x)) j ++ [true])) i x, ?_, ?_⟩
    · exact ⟨x, by simp [set, hij], rfl⟩
    · simp only [Exec]
      rw [set_get_put]
      · rw [set_override]
        rw [set_ne s hij x]
      · exact hij

theorem pair_step_true {i j : Nat} {s : Store} {x : Bits}
    (hi : s i = true :: true :: x) (hij : i ≠ j) :
    Exec (pairStep i j) s (set (set s i x) j (s j ++ [true, true])) := by
  change Exec (.seq (.get i true)
      (.seq (.put j true)
        (.alt (.seq (.get i false) (.put j false))
          (.seq (.get i true) (.put j true))))) s _
  refine ⟨set s i (true :: x), ⟨true :: x, by simpa using hi, rfl⟩, ?_⟩
  refine ⟨set (set s i (true :: x)) j
      ((set s i (true :: x)) j ++ [true]), ?_, ?_⟩
  · change set (set s i (true :: x)) j ((set s i (true :: x)) j ++ [true]) = _
    rfl
  · change Exec (.alt (.seq (.get i false) (.put j false))
      (.seq (.get i true) (.put j true)))
      (set (set s i (true :: x)) j ((set s i (true :: x)) j ++ [true])) _
    apply Or.inr
    refine ⟨set (set (set s i (true :: x)) j
        ((set s i (true :: x)) j ++ [true])) i x, ?_, ?_⟩
    · exact ⟨x, by simp [set, hij], rfl⟩
    · simp only [Exec]
      rw [set_get_put]
      · rw [set_override]
        rw [set_ne s hij x]
      · exact hij

theorem pair_path_shape {i j : Nat} (hij : i ≠ j) {s t : Store}
    (h : Path (Exec (pairStep i j)) s t) :
    ∃ a r, s i = escape a ++ r ∧ t i = r ∧
      t j = s j ++ escape a ∧ other i j s t := by
  induction h with
  | @stop z =>
      refine ⟨[], z i, by simp [escape], rfl, by simp [escape], ?_⟩
      intro m hmi hmj
      rfl
  | @next s u t hstep hrest ih =>
      rcases ih with ⟨a,r,e,rui,ruj,ruo⟩
      rcases hstep with ⟨v,hget,hreststep⟩
      rcases hget with ⟨x,hget,hvx⟩
      change Exec (.seq (.put j true)
        (.alt (.seq (.get i false) (.put j false))
          (.seq (.get i true) (.put j true)))) v u at hreststep
      rcases hreststep with ⟨w,hput,hchoice⟩
      change w = set v j (v j ++ [true]) at hput
      rw [hput] at hchoice
      cases hchoice with
      | inl hchoice =>
          rcases hchoice with ⟨a0,hget2,hput2⟩
          change u = set a0 j (a0 j ++ [false]) at hput2
          rcases hget2 with ⟨b,hget2,hva⟩
          have hxb : x = false :: b := by
            rw [hvx] at hget2
            simpa [set, hij, Ne.symm hij] using hget2
          have hu : u = set (set s i b) j (s j ++ [true, false]) := by
            calc
              u = set a0 j (a0 j ++ [false]) := hput2
              _ = set (set v i b) j ((set v i b) j ++ [true, false]) := by
                rw [hva]
                exact set_get_put v i j b true false hij
              _ = set (set s i b) j (s j ++ [true, false]) := by
                rw [hvx, set_override]
                rw [set_ne s hij b]
          have hui : u i = b := by
            rw [hu, set_ne _ (Ne.symm hij)]
            simp [set]
          have huj : u j = s j ++ [true, false] := by
            rw [hu, set_same]
          refine ⟨false :: a,r,?_,rui,?_,?_⟩
          · rw [hget, hxb, ← hui, e]
            rfl
          · rw [ruj, huj]
            simp [escape, List.append_assoc]
          · intro m hmi hmj
            calc
              t m = u m := ruo m hmi hmj
              _ = s m := by rw [hu, set_ne _ (Ne.symm hmj), set_ne _ (Ne.symm hmi)]

      | inr hchoice =>
          rcases hchoice with ⟨a0,hget2,hput2⟩
          change u = set a0 j (a0 j ++ [true]) at hput2
          rcases hget2 with ⟨b,hget2,hva⟩
          have hxb : x = true :: b := by
            rw [hvx] at hget2
            simpa [set, hij, Ne.symm hij] using hget2
          have hu : u = set (set s i b) j (s j ++ [true, true]) := by
            calc
              u = set a0 j (a0 j ++ [true]) := hput2
              _ = set (set v i b) j ((set v i b) j ++ [true, true]) := by
                rw [hva]
                exact set_get_put v i j b true true hij
              _ = set (set s i b) j (s j ++ [true, true]) := by
                rw [hvx, set_override]
                rw [set_ne s hij b]
          have hui : u i = b := by
            rw [hu, set_ne _ (Ne.symm hij)]
            simp [set]
          have huj : u j = s j ++ [true, true] := by
            rw [hu, set_same]
          refine ⟨true :: a,r,?_,rui,?_,?_⟩
          · rw [hget, hxb, ← hui, e]
            rfl
          · rw [ruj, huj]
            simp [escape, List.append_assoc]
          · intro m hmi hmj
            calc
              t m = u m := ruo m hmi hmj
              _ = s m := by rw [hu, set_ne _ (Ne.symm hmj), set_ne _ (Ne.symm hmi)]

theorem tree_escape_append (x y : Bits) :
    escape (x ++ y) = escape x ++ escape y := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [escape, ih]

theorem escape_delim_inj {a c w z : Bits} :
    escape a ++ (false :: w) = escape c ++ (false :: z) ↔
      a = c ∧ w = z := by
  induction a generalizing c w z with
  | nil =>
      cases c with
      | nil => simp [escape]
      | cons d c => simp [escape]
  | cons b a ih =>
      cases c with
      | nil => simp [escape]
      | cons d c =>
          simp only [escape, List.cons_append]
          constructor
          · intro h
            have h' : b = d ∧ escape a ++ false :: w = escape c ++ false :: z := by
              exact List.cons.inj (List.cons.inj h).2
            rcases h' with ⟨rfl,h'⟩
            rcases (ih (c := c) (w := w) (z := z)).mp h' with ⟨rfl,rfl⟩
            exact ⟨rfl,rfl⟩
          · rintro ⟨left,h⟩
            have h' : b = d ∧ a = c := List.cons.inj left
            rcases h' with ⟨rfl,rfl⟩
            exact congrArg (fun v => true :: b :: (escape a ++ false :: v)) h

theorem copy_until_false_path {i j : Nat} (hij : i ≠ j)
    (s : Store) (a b y : Bits)
    (hs : s i = escape a ++ [false] ++ escape b) (hj : s j = y) :
    Exec (copyUntilFalse i j) s
      (set (set s i (escape b)) j (y ++ escape a)) := by
  induction a generalizing s y with
  | nil =>
      let u := s
      have hstar : Path (Exec (pairStep i j)) s u := Path.stop
      have hget : Exec (.get i false) u
          (set (set s i (escape b)) j (y ++ escape [])) := by
        change ∃ x, u i = false :: x ∧
          set (set s i (escape b)) j (y ++ escape []) = set u i x
        refine ⟨escape b, ?_, ?_⟩
        · simp [u, hs, escape]
        · funext m
          by_cases hmi : m = i
          · subst m
            simp [u, set, hij]
          · by_cases hmj : m = j
            · subst m
              simp [u, set, hj, Ne.symm hij, escape]
            · simp [u, set, hmi, hmj]
      exact ⟨u, hstar, hget⟩
  | cons c a ih =>
      let u := set (set s i (escape a ++ [false] ++ escape b)) j
        (y ++ [true, c])
      have hstep : Exec (pairStep i j) s u := by
        cases c with
        | false =>
            have hi : s i = true :: false :: (escape a ++ [false] ++ escape b) := by
              simpa only [escape, List.cons_append] using hs
            have h := pair_step_false (s := s)
                (x := escape a ++ [false] ++ escape b) hi hij
            simpa only [u, hj] using h
        | true =>
            have hi : s i = true :: true :: (escape a ++ [false] ++ escape b) := by
              simpa only [escape, List.cons_append] using hs
            have h := pair_step_true (s := s)
                (x := escape a ++ [false] ++ escape b) hi hij
            simpa only [u, hj] using h
      have hui : u i = escape a ++ [false] ++ escape b := by
        unfold u
        simp [set, hij]
      have huj : u j = y ++ [true, c] := by
        unfold u
        simp [set]
      have htail := ih (s := u) (y := y ++ [true, c]) hui huj
      rcases htail with ⟨v,hstar,hget⟩
      change Path (Exec (pairStep i j)) u v at hstar
      refine ⟨v, Path.next hstep hstar, ?_⟩
      have htarget :
          set (set u i (escape b)) j ((y ++ [true, c]) ++ escape a) =
            set (set s i (escape b)) j (y ++ escape (c :: a)) := by
        funext m
        by_cases hmi : m = i
        · subst m
          rw [set_ne _ (Ne.symm hij), set_ne _ (Ne.symm hij)]
          simp [set]
        · by_cases hmj : m = j
          · subst m
            simp [set, escape]
          · simp [u, set, hmi, hmj]
      rw [← htarget]
      exact hget

theorem copy_until_false_iff {i j : Nat} (hij : i ≠ j)
    {s t : Store} {a b : Bits}
    (hs : s i = escape a ++ [false] ++ escape b) :
    Exec (copyUntilFalse i j) s t ↔
      ∃ y, s j = y ∧ t = set (set s i (escape b)) j (y ++ escape a) := by
  constructor
  · rintro ⟨u,hstar,hget⟩
    change Path (Exec (pairStep i j)) s u at hstar
    rcases pair_path_shape hij hstar with ⟨c,r,e,uri,urj,other⟩
    rcases hget with ⟨w,hfalse,ht⟩
    have hr : r = false :: w := uri.symm.trans hfalse
    have hdel : escape a ++ (false :: escape b) = escape c ++ (false :: w) := by
      calc
        escape a ++ (false :: escape b) = s i := by
          change escape a ++ ([false] ++ escape b) = s i
          simpa only [List.append_assoc] using hs.symm
        _ = escape c ++ r := e
        _ = escape c ++ (false :: w) := by rw [hr]
    rcases (escape_delim_inj.mp hdel) with ⟨hac,hbw⟩
    refine ⟨s j, rfl, ?_⟩
    funext m
    by_cases hmi : m = i
    · subst m
      rw [ht, set_same, set_ne _ (Ne.symm hij), set_same]
      exact hbw.symm
    · by_cases hmj : m = j
      · subst m
        calc
          t j = u j := by rw [ht, set_ne _ hij]
          _ = s j ++ escape c := urj
          _ = s j ++ escape a := by rw [hac]
          _ = set (set s i (escape b)) j (s j ++ escape a) j := by rw [set_same]
      · rw [ht, set_ne _ (Ne.symm hmi), set_ne _ (Ne.symm hmj),
          set_ne _ (Ne.symm hmi)]
        exact other m hmi hmj
  · rintro ⟨y,hy,rfl⟩
    exact copy_until_false_path hij s a b y hs hy

end Matching.Adversary.Run
