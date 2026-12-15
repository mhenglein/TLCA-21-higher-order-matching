import AdvRun

/-! # A finite controller for regular expressions -/

/-! A finite deterministic controller for every regular expression over the
    four queue actions.  The controller filters a fixed finite list of
    partial derivatives. Repeated entries are harmless. -/
namespace Matching.Adversary.Source

open Queue

def nullable : Rx → Bool
  | .fail => false
  | .unit => true
  | .letter _ => false
  | .plus p q => nullable p || nullable q
  | .seq p q => nullable p && nullable q
  | .star _ => true

def derivative : Rx → Action → List Rx
  | .fail, _ => []
  | .unit, _ => []
  | .letter b, a => if a = b then [.unit] else []
  | .plus p q, a => derivative p a ++ derivative q a
  | .seq p q, a =>
      (derivative p a).map (fun r => .seq r q) ++
        if nullable p then derivative q a else []
  | .star p, a => (derivative p a).map (fun r => .seq r (.star p))

theorem matches_nil_iff_nullable (p : Rx) :
    matchesLog p [] ↔ nullable p = true := by
  induction p with
  | fail => simp [matchesLog,nullable]
  | unit => simp [matchesLog,nullable]
  | letter a => simp [matchesLog,nullable]
  | plus p q ihp ihq => simp [matchesLog,nullable,ihp,ihq]
  | seq p q ihp ihq =>
      simp only [matchesLog,nullable,Bool.and_eq_true]
      constructor
      · rintro ⟨x,y,hxy,hp,hq⟩
        have hxlen : x.length = 0 := by
          have := congrArg List.length hxy
          simp only [List.length_nil,List.length_append] at this
          omega
        have hylen : y.length = 0 := by
          have := congrArg List.length hxy
          simp only [List.length_nil,List.length_append] at this
          omega
        have hx : x = [] := List.eq_nil_of_length_eq_zero hxlen
        have hy : y = [] := List.eq_nil_of_length_eq_zero hylen
        subst x; subst y
        exact ⟨ihp.mp hp,ihq.mp hq⟩
      · rintro ⟨hp,hq⟩
        exact ⟨[],[],by simp,ihp.mpr hp,ihq.mpr hq⟩
  | star p ih =>
      constructor
      · intro _
        rfl
      · intro _
        exact Many.nil

theorem many_nonempty_aux {P : Log → Prop} {z : Log} (h : Many P z) (hz : z ≠ []) :
    ∃ x y, z = x ++ y ∧ x ≠ [] ∧ P x ∧ Many P y := by
  induction h with
  | nil => exact False.elim (hz rfl)
  | @cons x y hp hm ih =>
      by_cases hx : x = []
      · subst x
        have hy : y ≠ [] := by
          intro e
          apply hz
          simp [e]
        exact ih hy
      · exact ⟨x,y,rfl,hx,hp,hm⟩

theorem matches_derivative (p : Rx) (a : Action) (w : Log) :
    matchesLog p (a :: w) ↔
      ∃ q ∈ derivative p a, matchesLog q w := by
  induction p generalizing w with
  | fail => simp [matchesLog,derivative]
  | unit => simp [matchesLog,derivative]
  | letter b =>
      by_cases h : a = b <;> simp [matchesLog,derivative,h]
  | plus p q ihp ihq =>
      simp only [matchesLog,derivative,List.mem_append]
      rw [ihp,ihq]
      constructor
      · rintro (⟨r,hr,hmatch⟩ | ⟨r,hr,hmatch⟩)
        · exact ⟨r,Or.inl hr,hmatch⟩
        · exact ⟨r,Or.inr hr,hmatch⟩
      · rintro ⟨r,hr,hmatch⟩
        cases hr with
        | inl hr => exact Or.inl ⟨r,hr,hmatch⟩
        | inr hr => exact Or.inr ⟨r,hr,hmatch⟩
  | seq p q ihp ihq =>
      constructor
      · rintro ⟨x,y,hxy,hp,hq⟩
        cases x with
        | nil =>
          have hn : nullable p = true := (matches_nil_iff_nullable p).mp hp
          have hq' : matchesLog q (a :: w) := by
            rw [hxy]
            simpa using hq
          obtain ⟨r,hr,hm⟩ := (ihq w).mp hq'
          exact ⟨r,List.mem_append_right _ (by
            simp [hn,hr]),hm⟩
        | cons b x =>
          cases hxy
          obtain ⟨r,hr,hm⟩ := (ihp x).mp hp
          exact ⟨.seq r q,List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩),
            ⟨x,y,rfl,hm,hq⟩⟩
      · rintro ⟨r,hr,hm⟩
        simp only [derivative,List.mem_append,List.mem_map] at hr
        cases hr with
        | inl hr =>
          obtain ⟨r₀,hr₀,rfl⟩ := hr
          obtain ⟨x,y,hxy,hpR,hq⟩ := hm
          have hp : matchesLog p (a :: x) := (ihp x).mpr ⟨r₀,hr₀,hpR⟩
          exact ⟨a :: x,y,by simp [hxy],hp,hq⟩
        | inr hr =>
          split at hr
          · next hn =>
            have hp : matchesLog p [] := (matches_nil_iff_nullable p).mpr hn
            have hq : matchesLog q (a :: w) := (ihq w).mpr ⟨r,hr,hm⟩
            exact ⟨[],a :: w,by simp,hp,hq⟩
          · next hn => cases hr
  | star p ih =>
      constructor
      · intro h
        obtain ⟨x,y,hxy,hx,hp,hmy⟩ :=
          many_nonempty_aux h (by simp)
        cases x with
        | nil => cases hx rfl
        | cons b x =>
          cases hxy
          obtain ⟨r,hr,hm⟩ := (ih x).mp hp
          exact ⟨.seq r (.star p),List.mem_map.mpr ⟨r,hr,rfl⟩,
            ⟨x,y,rfl,hm,hmy⟩⟩
      · rintro ⟨r,hr,hm⟩
        obtain ⟨r₀,hr₀,rfl⟩ := List.mem_map.mp hr
        obtain ⟨x,y,hxy,hrmatch,hstar⟩ := hm
        have hp : matchesLog p (a :: x) := (ih x).mpr
          ⟨r₀,hr₀,hrmatch⟩
        change Many (matchesLog p) (a :: w)
        change Many (matchesLog p) y at hstar
        have hmany : Many (matchesLog p) ((a :: x) ++ y) := Many.cons hp hstar
        simpa [hxy] using hmany

def pool : Rx → List Rx
  | .fail => [.fail]
  | .unit => [.unit]
  | .letter a => [.letter a,.unit]
  | .plus p q => .plus p q :: pool p ++ pool q
  | .seq p q => .seq p q :: pool q ++ (pool p).map (fun r => .seq r q)
  | .star p => .star p :: (pool p).map (fun r => .seq r (.star p))

theorem root_mem_pool (p : Rx) : p ∈ pool p := by
  induction p <;> simp [pool]

theorem derivative_mem_pool (p : Rx) {r : Rx} (hr : r ∈ pool p)
    (a : Action) {q : Rx} (hq : q ∈ derivative r a) : q ∈ pool p := by
  induction p generalizing r q with
  | fail =>
      simp only [pool,List.mem_cons,List.not_mem_nil] at hr
      rcases hr with rfl | hr
      · simp [derivative] at hq
      · cases hr
  | unit =>
      simp only [pool,List.mem_cons,List.not_mem_nil] at hr
      rcases hr with rfl | hr
      · simp [derivative] at hq
      · cases hr
  | letter b =>
      simp only [pool,List.mem_cons,List.not_mem_nil] at hr
      rcases hr with rfl | hr
      · simp [derivative] at hq
        rcases hq with ⟨hab,rfl⟩
        simp [pool]
      · rcases hr with rfl | hr
        · simp [derivative] at hq
        · cases hr
  | plus p₁ q₁ ihp ihq =>
      simp only [pool,List.mem_cons,List.mem_append] at hr
      rcases hr with (rfl | hr) | hr
      · simp only [derivative,List.mem_append] at hq
        rcases hq with hq | hq
        · exact List.mem_cons_of_mem _
            (List.mem_append_left (pool q₁) (ihp (root_mem_pool p₁) hq))
        · exact List.mem_cons_of_mem _
            (List.mem_append_right (pool p₁) (ihq (root_mem_pool q₁) hq))
      · exact List.mem_cons_of_mem _ (List.mem_append_left (pool q₁) (ihp hr hq))
      · exact List.mem_cons_of_mem _ (List.mem_append_right (pool p₁) (ihq hr hq))
  | seq p₁ q₁ ihp ihq =>
      simp only [pool,List.mem_cons,List.mem_append,List.mem_map] at hr
      rcases hr with (rfl | hr) | ⟨r,hr,rfl⟩
      · simp only [derivative,List.mem_append,List.mem_map] at hq
        rcases hq with hq | hq
        · obtain ⟨s,hs,rfl⟩ := hq
          exact List.mem_cons_of_mem _
            (List.mem_append_right (pool q₁)
              (List.mem_map.mpr ⟨s,ihp (root_mem_pool p₁) hs,rfl⟩))
        · split at hq
          · next hn =>
              exact List.mem_cons_of_mem _
                (List.mem_append_left ((pool p₁).map (fun r => .seq r q₁))
                  (ihq (root_mem_pool q₁) hq))
          · next hn => cases hq
      · exact List.mem_cons_of_mem _
          (List.mem_append_left ((pool p₁).map (fun r => .seq r q₁)) (ihq hr hq))
      · simp only [derivative,List.mem_append,List.mem_map] at hq
        rcases hq with hq | hq
        · obtain ⟨s,hs,rfl⟩ := hq
          exact List.mem_cons_of_mem _
            (List.mem_append_right (pool q₁)
              (List.mem_map.mpr ⟨s,ihp hr hs,rfl⟩))
        · split at hq
          · next hn =>
              exact List.mem_cons_of_mem _
                (List.mem_append_left ((pool p₁).map (fun r => .seq r q₁))
                  (ihq (root_mem_pool q₁) hq))
          · next hn => cases hq
  | star p ihp =>
      simp only [pool,List.mem_cons,List.mem_map] at hr
      rcases hr with rfl | ⟨r,hr,rfl⟩
      · simp only [derivative,List.mem_map] at hq
        obtain ⟨s,hs,rfl⟩ := hq
        exact List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨s,ihp (root_mem_pool p) hs,rfl⟩)
      · simp only [derivative,List.mem_append,List.mem_map] at hq
        rcases hq with hq | hq
        · obtain ⟨s,hs,rfl⟩ := hq
          exact List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨s,ihp hr hs,rfl⟩)
        · by_cases hn : nullable r = true
          · rw [ite_eq_left hn] at hq
            obtain ⟨s,hs,hseq⟩ := List.mem_map.mp hq
            exact List.mem_cons_of_mem _ (List.mem_map.mpr
              ⟨s,ihp (root_mem_pool p) hs,hseq⟩)
          · rw [ite_eq_right hn] at hq
            cases hq

def normalize (pool s : List Rx) : List Rx :=
  pool.filter (fun r => r ∈ s)

def stepSet (pool s : List Rx) (a : Action) : List Rx :=
  normalize pool (s.flatMap (fun r => derivative r a))

def someMatch (s : List Rx) (w : Log) : Prop :=
  ∃ r ∈ s, matchesLog r w

theorem normalize_mem (pool s : List Rx) (r : Rx) :
    r ∈ normalize pool s ↔ r ∈ pool ∧ r ∈ s := by
  simp [normalize]

theorem stepSet_subset_pool (pool s : List Rx) (a : Action) :
    ∀ {r}, r ∈ stepSet pool s a → r ∈ pool := by
  intro r hr
  exact (normalize_mem pool _ r).mp hr |>.1

theorem stepSet_matches (p : Rx) (s : List Rx)
    (hs : ∀ {r}, r ∈ s → r ∈ pool p) (a : Action) (w : Log) :
    someMatch (stepSet (pool p) s a) w ↔ someMatch s (a :: w) := by
  constructor
  · rintro ⟨q,hq,hmatch⟩
    have hq' : q ∈ s.flatMap (fun r => derivative r a) :=
      (normalize_mem (pool p) _ q).mp hq |>.2
    obtain ⟨r,hr,hqr⟩ := List.mem_flatMap.mp hq'
    exact ⟨r,hr, (matches_derivative r a w).mpr ⟨q,hqr,hmatch⟩⟩
  · rintro ⟨r,hr,hmatch⟩
    obtain ⟨q,hq,hrest⟩ := (matches_derivative r a w).mp hmatch
    have hqpool : q ∈ pool p := derivative_mem_pool p (hs hr) a hq
    have hqraw : q ∈ s.flatMap (fun r => derivative r a) :=
      List.mem_flatMap.mpr ⟨r,hr,hq⟩
    exact ⟨q,(normalize_mem (pool p) _ q).mpr ⟨hqpool,hqraw⟩,hrest⟩

def advance (p : Rx) : List Rx → Log → List Rx
  | s, [] => s
  | s, a :: w => advance p (stepSet (pool p) s a) w

theorem advance_matches (p : Rx) {s : List Rx}
    (hs : ∀ {r}, r ∈ s → r ∈ pool p) (w : Log) :
    someMatch (advance p s w) [] ↔ someMatch s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
      exact ((ih (stepSet_subset_pool (pool p) s a)).trans
        (stepSet_matches p s hs a w))

def accepting (s : List Rx) : Bool := s.any (fun r => nullable r)

theorem accepting_iff (s : List Rx) :
    accepting s = true ↔ someMatch s [] := by
  simp only [accepting,List.any_eq_true]
  constructor
  · intro h
    obtain ⟨r,hr,hn⟩ := h
    exact ⟨r,hr,(matches_nil_iff_nullable r).mpr hn⟩
  · rintro ⟨r,hr,hm⟩
    exact ⟨r,hr,(matches_nil_iff_nullable r).mp hm⟩

def subsets : List Rx → List (List Rx)
  | [] => [[]]
  | r :: rs => subsets rs ++ (subsets rs).map (List.cons r)

theorem filter_mem_subsets (l : List Rx) (f : Rx → Bool) :
    l.filter f ∈ subsets l := by
  induction l with
  | nil => simp [subsets]
  | cons r rs ih =>
      simp only [List.filter]
      split
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨rs.filter f,ih,rfl⟩)
      · exact List.mem_append_left _ ih

def states (p : Rx) := subsets (pool p)

theorem nil_mem_states (p : Rx) : [] ∈ states p := by
  change [] ∈ subsets (pool p)
  have h := filter_mem_subsets (pool p) (fun _ => false)
  have hf : ∀ l : List Rx, l.filter (fun _ => false) = [] := by
    intro l
    induction l <;> simp [List.filter]
  rw [hf] at h
  exact h

theorem states_pos (p : Rx) : 0 < (states p).length := by
  rw [List.length_pos_iff]
  intro h
  have := nil_mem_states p
  rw [h] at this
  cases this

def stateIndex (p : Rx) (s : List Rx) : Fin (states p).length :=
  if h : s ∈ states p then
    ⟨List.idxOf s (states p),List.idxOf_lt_length_of_mem h⟩
  else
    ⟨0,states_pos p⟩

theorem stateIndex_get (p : Rx) {s : List Rx} (hs : s ∈ states p) :
    (states p).get (stateIndex p s) = s := by
  unfold stateIndex
  split
  · next h =>
      exact List.getElem_idxOf (List.idxOf_lt_length_of_mem h)
  · next h => exact False.elim (h hs)

def initial (p : Rx) : List Rx := normalize (pool p) [p]

theorem initial_mem_states (p : Rx) : initial p ∈ states p := by
  unfold initial states normalize
  exact filter_mem_subsets (pool p) (fun r => r ∈ [p])

theorem initial_subset_pool (p : Rx) :
    ∀ {r}, r ∈ initial p → r ∈ pool p := by
  intro r hr
  exact (normalize_mem (pool p) [p] r).mp hr |>.1

theorem stepSet_mem_states (p : Rx) (s : List Rx) (a : Action) :
    stepSet (pool p) s a ∈ states p := by
  unfold stepSet states normalize
  exact filter_mem_subsets (pool p)
    (fun r => r ∈ s.flatMap (fun r => derivative r a))

theorem advance_mem_states (p : Rx) {s : List Rx}
    (hs : s ∈ states p) : ∀ w, advance p s w ∈ states p := by
  intro w
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih => exact ih (stepSet_mem_states p s a)

def compileMachine (p : Rx) : Machine (states p).length where
  start := stateIndex p (initial p)
  final := fun i => accepting ((states p).get i)
  put := fun i b =>
    stateIndex p (stepSet (pool p) ((states p).get i) (.put b))
  get := fun i b =>
    stateIndex p (stepSet (pool p) ((states p).get i) (.get b))

def compile (p : Rx) : Controller where
  size := (states p).length
  machine := compileMachine p

theorem drive_state (p : Rx) {s : List Rx} (hs : s ∈ states p) (w : Log) :
    drive (compile p).machine (stateIndex p s) w =
      stateIndex p (advance p s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
      cases a with
      | put b =>
          have hget : (states p).get (stateIndex p s) = s := stateIndex_get p hs
          simp only [drive,transit,compile,compileMachine,advance]
          rw [hget]
          exact ih (s := stepSet (pool p) s (.put b))
            (stepSet_mem_states p s (.put b))
      | get b =>
          have hget : (states p).get (stateIndex p s) = s := stateIndex_get p hs
          simp only [drive,transit,compile,compileMachine,advance]
          rw [hget]
          exact ih (s := stepSet (pool p) s (.get b))
            (stepSet_mem_states p s (.get b))

theorem initial_matches (p : Rx) (w : Log) :
    someMatch (initial p) w ↔ matchesLog p w := by
  constructor
  · rintro ⟨r,hr,hm⟩
    have hr' : r ∈ [p] := (normalize_mem (pool p) [p] r).mp hr |>.2
    have hrp : r = p := by simpa using hr'
    simpa [hrp] using hm
  · intro hm
    exact ⟨p,(normalize_mem (pool p) [p] p).mpr
      ⟨root_mem_pool p,List.mem_cons_self⟩,hm⟩

theorem compile_accepts_iff (p : Rx) (w : Log) :
    accepts (compile p).machine w ↔
      someMatch (advance p (initial p) w) [] := by
  change accepting ((states p).get
    (drive (compileMachine p) (stateIndex p (initial p)) w)) = true ↔ _
  have hd := drive_state p (initial_mem_states p) w
  erw [hd]
  rw [stateIndex_get p (advance_mem_states p (initial_mem_states p) w)]
  exact accepting_iff _

theorem correct (p : Rx) : Recognizes (compile p) p := by
  intro w
  rw [compile_accepts_iff,advance_matches p (initial_subset_pool p) w,
    initial_matches]

end Matching.Adversary.Source
