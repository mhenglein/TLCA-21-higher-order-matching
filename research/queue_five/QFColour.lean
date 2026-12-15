import QFScore

/-! # Restore the colours and both sequences from the counts -/

namespace Matching.Adversary.Five

inductive Exam (C : Type) where
  | total
  | group (g : Bool)
  | one (c : C)

variable {C : Type}

def all (C : Type) : Test C := ⟨fun _ => true,false⟩
def part (side : C → Bool) (g : Bool) (c : C) := side c == g

def exam [DecidableEq C] (side : C → Bool) : Exam C → Test C
  | .total => all C
  | .group g => ⟨part side g,true⟩
  | .one c => ⟨fun x => decide (x = c),true⟩

abbrev TaggedWord (C : Type) := List (Nat × C)

def born (n : Nat) : List (Event C) → TaggedWord C
  | [] => []
  | .give c :: l => (n,c) :: born (n+1) l
  | .take .. :: l => born n l

def colour (c : C) (w : List Nat) : TaggedWord C := w.map (fun i => (i,c))

def used : List (Event C) → TaggedWord C
  | [] => []
  | .give _ :: l => used l
  | .take c w :: l => colour c w ++ used l

def choose (f : C → Bool) (l : TaggedWord C) :=
  l.filter (fun x => f x.2)

def ids (l : TaggedWord C) := l.map Prod.fst

def subseq (f : C → Bool) (l : TaggedWord C) := ids (choose f l)

def Balanced (side : C → Bool) (l : List (Event C)) :=
  ∀ g, choose (part side g) (used l) = choose (part side g) (born 0 l)

theorem names_born (r : Test C) (n : Nat) (l : List (Event C)) :
    names r n l = subseq r.pick (born n l) := by
  induction l generalizing n with
  | nil => rfl
  | cons e l ih =>
    cases e with
    | take => exact ih n
    | give c =>
      rw [names,born,ih]
      cases h : r.pick c <;> simp [subseq,choose,ids,h]

theorem choose_colour (f : C → Bool) (c : C) (w : List Nat) :
    choose f (colour c w) = if f c then colour c w else [] := by
  induction w with
  | nil => simp [colour,choose]
  | cons i w ih =>
    cases e : f c <;> simp [choose,colour,e] at ih ⊢ <;> exact ih

theorem ids_colour (c : C) (w : List Nat) : ids (colour c w) = w := by
  simp [ids,colour,Function.comp_def]

theorem choose_append (f : C → Bool) (u v : TaggedWord C) :
    choose f (u ++ v) = choose f u ++ choose f v := List.filter_append u v

theorem ids_append (u v : TaggedWord C) : ids (u ++ v) = ids u ++ ids v := List.map_append

theorem calls_used (r : Test C) (l : List (Event C)) :
    calls r l = subseq r.pick (used l) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases e with
    | give => exact ih
    | take c w =>
      rw [calls,used,ih]
      unfold subseq
      rw [choose_append,choose_colour,ids_append]
      cases h : r.pick c <;> simp [ids_colour,show ids ([] : TaggedWord C) = [] from rfl]

theorem names_all (l : List (Event C)) : names (all C) 0 l = ids (born 0 l) := by
  rw [names_born,subseq]
  exact congrArg ids (List.filter_eq_self.mpr (fun _ _ => rfl))

theorem calls_all (l : List (Event C)) : calls (all C) l = ids (used l) := by
  rw [calls_used,subseq]
  exact congrArg ids (List.filter_eq_self.mpr (fun _ _ => rfl))

theorem in_ids {l : TaggedWord C} {i : Nat} :
    i ∈ ids l ↔ ∃ c, (i,c) ∈ l := by
  simp [ids,List.mem_map]

theorem in_selection {l : TaggedWord C} {i : Nat} {f : C → Bool} :
    i ∈ subseq f l ↔ ∃ c, (i,c) ∈ l ∧ f c = true := by
  simp [subseq,in_ids,choose]

theorem in_colour {c : C} {i : Nat} {w : List Nat} {a : C} :
    (i,a) ∈ colour c w ↔ i ∈ w ∧ c = a := by
  constructor
  · intro h
    obtain ⟨x,m,p⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
    exact ⟨m,rfl⟩
  · rintro ⟨m,rfl⟩
    exact List.mem_map.mpr ⟨i,m,rfl⟩

theorem born_prior {l : List (Event C)} {n : Nat} (h : ScopedEvents n l) :
    ∀ i c, (i,c) ∈ used l → i < n ∨ i ∈ ids (born n l) := by
  induction l generalizing n with
  | nil => simp [used]
  | cons e l ih =>
    cases e with
    | take a w =>
      intro i c m
      rcases List.mem_append.mp m with s|t
      · exact .inl (h.1 i (in_colour.mp s).1)
      · exact ih h.2 i c t
    | give a =>
      intro i c m
      rcases ih (n := n+1) h i c m with s|t
      · by_cases e : i = n
        · subst i
          exact .inr (.head _)
        · exact .inl (by omega)
      · exact .inr (.tail _ t)

theorem count_one {i : Nat} {w : List Nat} (h : w.Nodup) (m : i ∈ w) :
    w.count i = 1 := by
  induction w with
  | nil => cases m
  | cons x w ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    by_cases e : x = i
    · subst x
      rw [List.count_cons_self,List.count_eq_zero.mpr a]
    · rw [List.count_cons,beq_eq_false_iff_ne.mpr e]
      exact ih b ((List.mem_cons.mp m).resolve_left (Ne.symm e))

theorem id_unique {l : TaggedWord C} {i : Nat} {a b : C}
    (c : (ids l).count i = 1) (p : (i,a) ∈ l) (q : (i,b) ∈ l) : a = b := by
  induction l with
  | nil => cases p
  | cons t l ih =>
    obtain ⟨n,d⟩ := t
    by_cases v : n = i
    · subst n
      have h : i ∉ ids l := List.count_eq_zero.mp (Nat.succ.inj (by
        change (i :: ids l).count i = 1 at c
        rwa [List.count_cons_self] at c))
      have e (y : C) (r : (i,y) ∈ (i,d) :: l) : y = d := by
        rcases List.mem_cons.mp r with f|f
        · exact (Prod.mk.inj f).2
        · exact False.elim (h (in_ids.mpr ⟨y,f⟩))
      exact (e a p).trans (e b q).symm
    · have e (y : C) (r : (i,y) ∈ (n,d) :: l) : (i,y) ∈ l :=
        (List.mem_cons.mp r).resolve_left (fun q => v (Prod.mk.inj q).1.symm)
      apply ih _ (e a p) (e b q)
      simpa [ids,List.count_cons,v] using c

theorem id_lists {u v l : TaggedWord C}
    (h : ∀ i a b, (i,a) ∈ l → (i,b) ∈ l → a = b)
    (a : ∀ x ∈ u, x ∈ l) (b : ∀ x ∈ v, x ∈ l) (e : ids u = ids v) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [ids]
  | cons x u ih =>
    cases v with
    | nil => cases e
    | cons y v =>
      obtain ⟨i,c⟩ := x
      obtain ⟨j,d⟩ := y
      obtain ⟨eq,z⟩ := List.cons.inj e
      change i = j at eq
      subst j
      have g := h i c d (a _ (.head _)) (b _ (.head _))
      rw [g,ih (fun x q => a x (.tail _ q)) (fun x q => b x (.tail _ q)) z]

variable [DecidableEq C] {side : C → Bool} {l : List (Event C)}

def Pass (side : C → Bool) (l : List (Event C)) :=
  ∀ a, points (exam side a) 0 l = 1

theorem exactly_one (scope : ScopedEvents 0 l) (h : Pass side l)
    {i : Nat} (m : i ∈ ids (born 0 l)) :
    (ids (used l)).count i = 1 := by
  have x := (points_one _ _ _ scope).mp (h .total)
  change ∀ n ∈ names (all C) 0 l, (calls (all C) l).count n = 1 at x
  rw [names_all,calls_all] at x
  exact x _ m

theorem present (scope : ScopedEvents 0 l) (h : Pass side l)
    {i : Nat} {c : C} (m : (i,c) ∈ born 0 l) : (i,c) ∈ used l := by
  let a := exam side (.one c)
  have x := (points_one _ _ _ scope).mp (h (.one c))
  change retain (names a 0 l) (calls a l) = names a 0 l at x
  rw [names_born,calls_used] at x
  have y : i ∈ subseq a.pick (born 0 l) := in_selection.mpr ⟨c,m,by simp [a,exam]⟩
  have e : i ∈ retain (subseq a.pick (born 0 l)) (subseq a.pick (used l)) := x.symm ▸ y
  obtain ⟨d,v,s⟩ := in_selection.mp (List.mem_filter.mp e).1
  have eq : d = c := of_decide_eq_true s
  exact eq ▸ v

theorem matched (scope : ScopedEvents 0 l) (h : Pass side l)
    {i : Nat} {c : C} (m : (i,c) ∈ used l) : (i,c) ∈ born 0 l := by
  have a := (born_prior scope i c m).resolve_left (Nat.not_lt_zero _)
  obtain ⟨d,p⟩ := in_ids.mp a
  have q := present scope h p
  exact id_unique (exactly_one scope h a) q m ▸ p

theorem balance_of_pass (scope : ScopedEvents 0 l) (h : Pass side l) :
    Balanced side l := by
  intro g
  let a := exam side (.group g)
  have eq := (points_one _ _ _ scope).mp (h (.group g))
  change retain (names a 0 l) (calls a l) = names a 0 l at eq
  rw [names_born,calls_used] at eq
  have f : retain (subseq a.pick (born 0 l)) (subseq a.pick (used l)) =
      subseq a.pick (used l) := by
    apply List.filter_eq_self.mpr
    intro i v
    obtain ⟨c,r,p⟩ := in_selection.mp v
    exact decide_eq_true (in_selection.mpr ⟨c,matched scope h r,p⟩)
  rw [f] at eq
  apply id_lists (l := used l) _ _ _ eq
  · intro i c d b e
    have z := in_ids.mpr ⟨c,matched scope h b⟩
    exact id_unique (exactly_one scope h z) b e
  · exact fun x v => (List.mem_filter.mp v).1
  · rintro ⟨i,c⟩ v
    exact present scope h (List.mem_filter.mp v).1

omit [DecidableEq C] in
theorem balanced_perm (h : Balanced side l) : (used l).Perm (born 0 l) := by
  have e (w : TaggedWord C) :
      (choose (part side true) w ++ choose (part side false) w).Perm w := by
    simpa [part,choose] using List.filter_append_perm (fun x : Nat × C => side x.2) w
  have v := e (used l)
  rw [h,h] at v
  exact v.symm.trans (e _)

theorem pick_one (side : C → Bool) (c : C) (w : TaggedWord C) :
    choose (fun x => decide (x = c)) (choose (part side (side c)) w) =
    choose (fun x => decide (x = c)) w := by
  unfold choose
  rw [List.filter_filter]
  apply List.filter_congr
  rintro ⟨i,d⟩ _
  by_cases e : d = c <;> simp [part,e]

omit [DecidableEq C] in
theorem equal_ordered (r : Test C) (ord : r.ordered = true) (scope : ScopedEvents 0 l)
    (h : choose r.pick (used l) = choose r.pick (born 0 l)) :
    points r 0 l = 1 := by
  rw [points_one _ _ _ scope,names_born,calls_used,Correct,ord,ite_eq_left rfl,subseq,subseq,h]
  exact List.filter_eq_self.mpr (fun _ a => decide_eq_true a)

theorem pass_of_balance (scope : ScopedEvents 0 l) (h : Balanced side l) : Pass side l := by
  intro a
  cases a with
  | total =>
    rw [points_one _ _ _ scope]
    change ∀ i ∈ names (all C) 0 l, (calls (all C) l).count i = 1
    intro i m
    have e : (calls (all C) l).Perm (names (all C) 0 l) := by
      rw [names_all,calls_all]
      exact (balanced_perm h).map _
    rw [e.count_eq]
    exact count_one (names_nodup _ _ _) m
  | group g => exact equal_ordered _ rfl scope (h g)
  | one c =>
    apply equal_ordered _ rfl scope
    exact (pick_one side c _).symm.trans ((congrArg (choose (fun x => decide (x = c)))
      (h (side c))).trans (pick_one side c _))

end Matching.Adversary.Five
