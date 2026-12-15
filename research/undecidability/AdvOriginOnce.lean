import AdvPackTarget

/-! # Extracting a successful argument from nested calls -/

/-! A renaming changes only marks at the answer atom. It leaves
    every value at a data type over atom zero unchanged. -/
namespace Matching.Adversary.Origin

open Trim Arena
open Powers (Model Counts dark black nil)
variable {a b T D : Ty} {Γ Δ : Ctx} {n m j : Nat} {p : Model D → Bool}
abbrev Tag := Option Nat

def Map (φ : Tag → Tag) : (a : Ty) → Model a → Model a → Prop
  | .atom i, x, y => if i = 1 then φ x = y else x = y
  | .arr a b, f, g => ∀ x y, Map φ a x y → Map φ b (f x) (g y)

variable {φ : Tag → Tag}

theorem black_map (h : φ none = none) (a : Ty) : Map φ a (black a) (black a) := by
  induction a with
  | atom i =>
    by_cases e : i = 1
    · subst i
      exact h
    · simp [Map,e]
  | arr _ _ _ ih => exact fun _ _ _ => ih

theorem map_term (h : φ none = none) (t : Tm Γ a) (e g : Assignment Counts Γ)
    (s : ∀ {b} (i : Var Γ b), Map φ b (e i) (g i)) :
    Map φ a (eval dark e t) (eval dark g t) := by
  induction t with
  | var i => exact s i
  | con => exact black_map h _
  | app _ _ f x => exact f e g s _ _ (x e g s)
  | lam _ v =>
    intro x y r
    apply v (extend x e) (extend y g)
    intro _ i
    cases i with
    | vz => exact r
    | vs i => exact s i

theorem map_closed (h : φ none = none) (t : Tm [] a) :
    Map φ a (eval dark nil t) (eval dark nil t) :=
  map_term h t nil nil (fun i => nomatch i)

theorem map_pure (t : Arena.Pure a) (x y : Model a) : Map φ a x y ↔ x = y := by
  induction a with
  | atom i =>
    have e : i = 0 := t
    subst i
    rfl
  | arr a b l r =>
    constructor
    · intro h
      funext u
      exact (r t.2 _ _).mp (h _ _ ((l t.1 u u).mpr rfl))
    · rintro rfl u v h
      cases (l t.1 u v).mp h
      exact (r t.2 _ _).mpr rfl

abbrev Key (D : Ty) := D ⇒ Ans
abbrev Ask (T : Ty) := T ⇒ Ans
abbrev Reader (T D : Ty) := T ⇒ Key D ⇒ Ans

def mark (p : Model D → Bool) (k : Tag) : Model (Key D) :=
  fun x => if p x then k else none

theorem mark_map (t : Arena.Pure D) (h : φ none = none) (p : Model D → Bool) (k : Tag) :
    Map φ (Key D) (mark p k) (mark p (φ k)) := by
  intro x y r
  cases (map_pure t _ _).mp r
  change φ (if p x then k else none) = if p x then φ k else none
  split
  · rfl
  · exact h

theorem mark_none (p : Model D → Bool) : mark p none = black (Key D) := by
  funext x
  change (if p x then (none : Tag) else none) = none
  cases h : p x <;> rfl

theorem ans_dark (t : Tm [] Ans) : eval dark nil t = none :=
  (show none = eval dark nil t from map_closed (φ := fun _ => none) rfl t).symm

end Matching.Adversary.Origin

/-! Both sides have access to marks 1 through n. Only the right
    side may also observe mark 0. The same term can be used after
    fresh marks have been added at the front of the context. -/
namespace Matching.Adversary.Origin

open Trim Arena
open Powers (Model Counts dark black nil)
variable {a b T D : Ty} {Γ Δ : Ctx} {n m j : Nat} {p : Model D → Bool}
variable {b₀ : Bool}

def top (D : Ty) (b : Bool) : Ctx := if b then [Key D] else []

def scope (D : Ty) (b : Bool) : Nat → Ctx
  | 0 => top D b
  | n+1 => Key D :: scope D b n

def atTop (p : Model D → Bool) : (b : Bool) → Assignment Counts (top D b)
  | false => nil
  | true => extend (a := Key D) (mark p (some 0)) nil

def supply (p : Model D → Bool) (b : Bool) :
    (n : Nat) → Assignment Counts (scope D b n)
  | 0 => atTop p b
  | n+1 => extend (a := Key D) (mark p (some (n+1))) (supply p b n)

def Has (p : Model D → Bool) (b : Bool) (n : Nat) (a : Ty) (x : Model a) :=
  ∃ t : Tm (scope D b n) a, eval dark (supply p b n) t = x

def Covers (p : Model D → Bool) (b : Bool) (n : Nat) (e : Assignment Counts Γ) :=
  ∀ {a} (i : Var Γ a), Has p b n a (e i)

theorem has_term (t : Tm Γ a) (e : Assignment Counts Γ) (h : Covers p b₀ n e) :
    Has p b₀ n a (eval dark e t) := by
  let σ : Sub Γ (scope D b₀ n) := fun i => Classical.choose (h i)
  refine ⟨sub σ t,?_⟩
  rw [eval_sub]
  congr 1
  funext _ i
  exact Classical.choose_spec (h i)

theorem has_closed (t : Tm [] a) : Has p b₀ n a (eval dark nil t) :=
  has_term t nil (fun i => nomatch i)

theorem Has.app {f : Model (a ⇒ b)} {x : Model a} (h : Has p b₀ n (a ⇒ b) f)
    (k : Has p b₀ n a x) : Has p b₀ n b (f x) := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨u,rfl⟩ := k
  exact ⟨.app t u,rfl⟩

theorem Has.lift {x : Model a} (h : Has p b₀ n a x) (k : n ≤ m) :
    Has p b₀ m a x := by
  induction k with
  | refl => exact h
  | @step m _ ih =>
    obtain ⟨t,rfl⟩ := ih
    exact ⟨ren (shift (a := Key D)) t,eval_ren dark t (shift (a := Key D)) (supply p b₀ (m+1))⟩

theorem has_fresh : Has p b₀ (n+1) (Key D) (mark p (some (n+1))) := ⟨.var .vz,rfl⟩

theorem has_special : Has p true 0 (Key D) (mark p (some 0)) := ⟨.var .vz,rfl⟩

theorem has_black : Has p b₀ n a (black a) := ⟨.con 0,rfl⟩

theorem has_empty {x : Model a} (h : Has p false 0 a x) :
    ∃ t : Tm [] a, eval dark nil t = x := h

variable {φ : Tag → Tag}

theorem map_supply (u : Arena.Pure D) (h : φ none = none)
    (r : ∀ k ≤ n, φ (some k) = some k) (i : Var (scope D b₀ n) a) :
    Map φ a (supply p b₀ n i) (supply p b₀ n i) := by
  induction n generalizing a with
  | zero =>
    cases b₀ with
    | false => exact nomatch i
    | true =>
      change Var [Key D] a at i
      cases i with
      | vz =>
        have z := mark_map u h p (some 0)
        rw [r _ (Nat.le_refl _)] at z
        exact z
      | vs i => exact nomatch i
  | succ n ih =>
    change Var (Key D :: scope D b₀ n) a at i
    cases i with
    | vz =>
      have z := mark_map u h p (some (n+1))
      rw [r _ (Nat.le_refl _)] at z
      exact z
    | vs i => exact ih (fun k v => r k (Nat.le_succ_of_le v)) i

theorem Has.map {x : Model a} (k : Has p b₀ n a x) (u : Arena.Pure D)
    (h : φ none = none) (r : ∀ j ≤ n, φ (some j) = some j) : Map φ a x x := by
  obtain ⟨t,rfl⟩ := k
  exact map_term h t _ _ (fun i => map_supply u h r i)

end Matching.Adversary.Origin

/-! Removing all the old marks from a left input produces a closed
    term, while preserving the effect of one new mark supplied later. -/
namespace Matching.Adversary.Origin

open Trim Arena
open Powers (Model Counts dark black nil)
variable {a b T D : Ty} {Γ Δ : Ctx} {n m j : Nat} {p : Model D → Bool}
variable {φ : Tag → Tag}

def blank : Assignment Counts Γ := fun {_} _ => black _

theorem erase_supply (u : Arena.Pure D) (h : φ none = none)
    (r : ∀ k ≤ n, φ (some k) = none) (i : Var (scope D false n) a) :
    Map φ a (supply p false n i) (blank i) := by
  induction n generalizing a with
  | zero => exact nomatch i
  | succ n ih =>
    change Var (Key D :: scope D false n) a at i
    cases i with
    | vz =>
      have z := mark_map u h p (some (n+1))
      rw [r _ (Nat.le_refl _),mark_none] at z
      exact z
    | vs i => exact ih (fun k v => r k (Nat.le_succ_of_le v)) i

theorem Has.close {x : Model a} (k : Has p false n a x) (u : Arena.Pure D)
    (h : φ none = none) (r : ∀ j ≤ n, φ (some j) = none) :
    ∃ t : Tm [] a, Map φ a x (eval dark nil t) := by
  obtain ⟨t,rfl⟩ := k
  refine ⟨sub (fun _ => .con 0) t,?_⟩
  rw [eval_sub]
  exact map_term h t _ blank (fun i => erase_supply u h r i)

/-- Rename just the next mark, leaving the entire old scope intact. -/
def changeLast (n : Nat) (k : Tag) (t : Tag) := if t = some (n+1) then k else t

theorem change_old (z : Tag) (l : j ≤ n) : changeLast n z (some j) = some j := by
  simp [changeLast,show j ≠ n+1 by omega]

def isolate (n : Nat) (t : Tag) := if t = some (n+1) then t else none

theorem isolate_old (l : j ≤ n) : isolate n (some j) = none := by
  simp [isolate,show j ≠ n+1 by omega]

theorem keep (q : Tm [] (Reader T D)) (u : Arena.Pure D) {x : Model T} {b : Bool}
    (hx : Has p b n T x) (z : Tag) :
    changeLast n z (eval dark nil q x (mark p (some (n+1)))) = eval dark nil q x (mark p z) := by
  have h : changeLast n z none = none := rfl
  have a := map_closed h q x x (hx.map u h (fun _ => change_old _))
    _ _ (mark_map u h p (some (n+1)))
  change changeLast n z (eval dark nil q x (mark p (some (n+1)))) =
    eval dark nil q x (mark p (changeLast n z (some (n+1)))) at a
  rw [show changeLast n z (some (n+1)) = z by simp [changeLast]] at a
  exact a

def Wins (q : Tm [] (Reader T D)) (p : Model D → Bool) :=
  ∃ t : Tm [] T, eval dark nil q (eval dark nil t) (mark p (some 0)) = some 0

theorem fresh_wins (q : Tm [] (Reader T D)) (u : Arena.Pure D) {x : Model T}
    (hx : Has p false n T x)
    (e : eval dark nil q x (mark p (some (n+1))) = some (n+1)) : Wins q p := by
  let ψ := fun i => changeLast n (some 0) (isolate n i)
  have h : ψ none = none := rfl
  have r : ∀ j ≤ n, ψ (some j) = none := by
    intro j l
    unfold ψ
    rw [isolate_old l]
    exact h
  obtain ⟨t,s⟩ := hx.close u h r
  have z := map_closed h q _ _ s _ _ (mark_map u h p (some (n+1)))
  change ψ (eval dark nil q x (mark p (some (n+1)))) =
    eval dark nil q (eval dark nil t) (mark p (ψ (some (n+1)))) at z
  rw [e,show ψ (some (n+1)) = some 0 by simp [ψ,changeLast,isolate]] at z
  exact ⟨t,z.symm⟩

end Matching.Adversary.Origin

/-! A logical relation with an unlimited supply of shared marks.
    The top world permits arbitrary semantic arguments, so on pure
    data types the relation implies actual function-space equality. -/
namespace Matching.Adversary.Origin

open Trim Arena
open Powers (Model Counts dark black nil)
variable {a b T D : Ty} {Γ Δ : Ctx} {n m j : Nat} {p : Model D → Bool}

abbrev World := Option Nat

def Later : World → World → Prop
  | _, none => True
  | none, some _ => False
  | some i, some j => i ≤ j

variable {w u v : World}

theorem here (w) : Later w w := by cases w <;> simp [Later]

theorem Later.trans (h : Later w u) (k : Later u v) : Later w v := by
  cases w <;> cases u <;> cases v <;> simp only [Later] at *
  all_goals first | trivial | contradiction | omega

def Allowed (p : Model D → Bool) (b : Bool) (w : World) (a : Ty) (x : Model a) :=
  ∀ n, w = some n → Has p b n a x

theorem Allowed.lift {b : Bool} {x : Model a} (h : Allowed p b w a x) (k : Later w u) :
    Allowed p b u a x := by
  rintro m rfl
  cases w with
  | none => contradiction
  | some n => exact (h n rfl).lift k

def Rel (p : Model D → Bool) (w : World) : (a : Ty) → Model a → Model a → Prop
  | .atom i, x, y =>
    if i = 1 then ∀ n, w = some n → ∀ k, y = some k → x = some k else x = y
  | .arr a b, f, g =>
    ∀ z, Later w z → ∀ x y, Allowed p false z a x → Allowed p true z a y →
      Rel p z a x y → Rel p z b (f x) (g y)

theorem Rel.lift {x y : Model a} (h : Rel p w a x y) (k : Later w u) : Rel p u a x y := by
  cases a with
  | atom i =>
    by_cases f : i = 1
    · subst i
      rintro m rfl
      cases w with
      | none => contradiction
      | some n => exact h _ rfl
    · simpa only [Rel,ite_eq_right f] using h
  | arr a b => exact fun _ z => h _ (k.trans z)

theorem black_rel (a) : Rel p w a (black a) (black a) := by
  induction a generalizing w with
  | atom i =>
    by_cases e : i = 1
    · subst i
      exact fun _ _ _ v => nomatch v
    · simp [Rel,e]
  | arr _ _ _ ih => exact fun _ _ _ _ _ _ _ => ih

theorem rel_term (t : Tm Γ a) (e g : Assignment Counts Γ)
    (l : ∀ {b} (i : Var Γ b), Allowed p false w b (e i))
    (r : ∀ {b} (i : Var Γ b), Allowed p true w b (g i))
    (h : ∀ {b} (i : Var Γ b), Rel p w b (e i) (g i)) :
    Rel p w a (eval dark e t) (eval dark g t) := by
  induction t generalizing w with
  | var i => exact h i
  | con => exact black_rel _
  | app _ x f v =>
    exact f e g l r h w (here w) _ _
      (fun m a => has_term x e (fun i => l i m a))
      (fun m a => has_term x g (fun i => r i m a)) (v e g l r h)
  | lam _ ih =>
    intro z k x y b c q
    apply ih (extend x e) (extend y g)
    · intro _ i
      cases i with
      | vz => exact b
      | vs i => exact (l i).lift k
    · intro _ i
      cases i with
      | vz => exact c
      | vs i => exact (r i).lift k
    · intro _ i
      cases i with
      | vz => exact q
      | vs i => exact (h i).lift k

theorem rel_closed (t : Tm [] a) : Rel p w a (eval dark nil t) (eval dark nil t) :=
  rel_term t nil nil (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i)

end Matching.Adversary.Origin

/-! A higher-order context cannot synthesize a new successful
    observation by nesting calls to an unsuccessful query. -/
namespace Matching.Adversary.Origin

open Trim Arena
open Powers (Model Counts dark black nil)
variable {a b T D : Ty} {Γ Δ : Ctx} {n m j : Nat} {p : Model D → Bool}
variable {w : World}

theorem rel_top (h : Arena.Pure a) (x y : Model a) :
    Rel p none a x y ↔ x = y := by
  induction a with
  | atom i =>
    have e : i = 0 := h
    subst i
    rfl
  | arr a b l r =>
    constructor
    · intro u
      funext z
      exact (r h.2 _ _).mp (u none (here _) z z (fun _ v => nomatch v)
        (fun _ v => nomatch v) ((l h.1 _ _).mpr rfl))
    · rintro rfl z v i j _ _ k
      cases z with
      | some => contradiction
      | none =>
        cases (l h.1 _ _).mp k
        exact (r h.2 _ _).mpr rfl

theorem rel_mark (t : Arena.Pure D) (k : Tag) :
    Rel p w (Key D) (mark p k) (mark p k) := by
  intro z _ x y _ _ s
  have i : Later z none := by cases z <;> trivial
  cases (rel_top t _ _).mp (s.lift i)
  exact fun _ _ _ e => e

def query (q : Tm [] (Reader T D)) (p : Model D → Bool) (k : Tag) : Model (Ask T) :=
  fun x => eval dark nil q x (mark p k)

theorem fresh_compare (q : Tm [] (Reader T D)) (t : Arena.Pure D)
    {x y : Model T} (l : Has p false n T x) (r : Has p true n T y)
    (h : Rel p (some n) T x y) :
    ∀ j, query q p (some (n+1)) y = some j → query q p (some (n+1)) x = some j := by
  have k : Later (some n) (some (n+1)) := Nat.le_succ _
  have z := rel_closed (p := p) (w := some n) q (some n) (here _) x y
    (by rintro _ e; cases e; exact l) (by rintro _ e; cases e; exact r) h
  exact z (some (n+1)) k _ _ (by rintro _ e; cases e; exact has_fresh)
    (by rintro _ e; cases e; exact has_fresh) (rel_mark t (some (n+1))) _ rfl

theorem rel_query (q : Tm [] (Reader T D)) (t : Arena.Pure D) (bad : ¬ Wins q p) :
    Rel p (some 0) (Ask T) (query q p none) (query q p (some 0)) := by
  intro u _ x y l r h
  rintro n rfl i e
  have hl := l n rfl
  have hr := r n rfl
  have k : changeLast n (some 0) (query q p (some (n+1)) y) = some i :=
    (keep q t hr _).trans e
  by_cases a : query q p (some (n+1)) y = some (n+1)
  · exact (bad (fresh_wins q t hl (fresh_compare q t hl hr h _ a))).elim
  · have z : query q p (some (n+1)) y = some i := (ite_eq_right a).symm.trans k
    have v := fresh_compare q t hl hr h _ z
    have d : query q p (some (n+1)) x ≠ some (n+1) := fun f => a (z.trans (v.symm.trans f))
    exact (keep q t hl none).symm.trans ((ite_eq_right d).trans v)

theorem has_query_left (q : Tm [] (Reader T D)) :
    Has p false 0 (Ask T) (query q p none) := by
  unfold query
  rw [mark_none]
  exact ⟨.lam (.app (.app (sub empty q) (.var .vz)) (.con 0)),by
    funext x
    change eval dark (extend x nil) (sub empty q) x (black _) = _
    rw [eval_sub]
    have h : (fun {a} (i : Var [] a) => eval dark (extend x nil) (empty i)) =
        @nil := by funext _ i; cases i
    rw [h]⟩

theorem has_query_right (q : Tm [] (Reader T D)) :
    Has p true 0 (Ask T) (query q p (some 0)) := by
  refine ⟨.lam (.app (.app (sub empty q) (.var .vz)) (.var (.vs .vz))),?_⟩
  funext y
  let e : Assignment Counts [T,Key D] := extend y (supply p true 0)
  change eval dark e (sub empty q) y (mark p (some 0)) = _
  rw [eval_sub]
  have h : (fun {a} (i : Var [] a) => eval dark e (empty i)) = @nil := by funext _ i; cases i
  rw [h]
  rfl

theorem origin (q : Tm [] (Reader T D)) (t : Arena.Pure D)
    (z : Tm [] (Ask (Ask T))) (h : eval dark nil z (query q p (some 0)) = some j) :
    Wins q p := by
  apply Classical.byContradiction
  intro bad
  have l := has_query_left (p := p) q
  have r := has_query_right (p := p) q
  have a := rel_closed (p := p) (w := some 0) z _ (here _) _ _
    (by rintro _ e; cases e; exact l) (by rintro _ e; cases e; exact r)
    (rel_query q t bad) 0 rfl j h
  obtain ⟨v,b⟩ := has_empty ((has_closed z).app l)
  exact nomatch (ans_dark v).symm.trans (b.trans a)

end Matching.Adversary.Origin
