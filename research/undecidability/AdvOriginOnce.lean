import AdvOriginRel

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
  · have z : query q p (some (n+1)) y = some i := (if_neg a).symm.trans k
    have v := fresh_compare q t hl hr h _ z
    have d : query q p (some (n+1)) x ≠ some (n+1) := fun f => a (z.trans (v.symm.trans f))
    exact (keep q t hl none).symm.trans ((if_neg d).trans v)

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
