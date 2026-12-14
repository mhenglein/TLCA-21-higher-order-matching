import AdvHidden

/-! # Testing a body against every path through a binary tree -/

/-! A pair of tests of a closed argument. Each of two derived functions
preserves positive numerals. One of them must reset every positive input. -/
namespace Matching.Adversary.Branch

open Trim Hidden Powers

variable {Γ : Ctx} {a b : Ty}

def positiveC (t : Tm [] C) := ∃ n, Conv t (numeral (n+1))

def neutral (f : Tm [] A) := Conv (.app f one) one

theorem propagate (f : Tm [] A) (h : neutral f) :
    (∀ t, positiveC t → Conv (.app f t) one) ∨
    (∀ t, positiveC t → positiveC (.app f t) ∧ (Conv (.app f t) one → Conv t one)) := by
  have q : observe (.app f (numeral (0+1))) = some 1 := recognize.mpr h
  rcases unary_poly f with u | ⟨p,u⟩
  · rw [u] at q; cases q
  obtain ⟨js,r⟩ := one_weight (Option.some.inj ((u 0).symm.trans q))
  have v (t : Tm [] C) (n : Nat) (e : Conv t (numeral (n+1))) :
      Conv (.app f t) (numeral (product js (fun _ => n))) :=
    (Conv.app (.refl _) e).trans (recognize.mp ((u n).trans (congrArg some (r _))))
  cases js with
  | nil =>
    left
    rintro t ⟨n,g⟩
    exact v t n g
  | cons j js =>
    right
    rintro t ⟨n,g⟩
    have w := v t n g
    have d := big j js n
    constructor
    · obtain ⟨m,k⟩ := Nat.exists_eq_succ_of_ne_zero
        (show product (j :: js) (fun _ => n) ≠ 0 by omega)
      rw [k] at w
      exact ⟨m,w⟩
    · intro u
      have p : observe (.app f t) = some 1 := recognize.mpr u
      have e := Option.some.inj ((recognize.mpr w).symm.trans p)
      have r : n = 0 := by omega
      subst n
      exact g

theorem preserves (f : Tm [] A) (h : neutral f) (t : Tm [] C)
    (p : positiveC t) : positiveC (.app f t) := by
  rcases propagate f h with k|k
  · exact ⟨0,k t p⟩
  · exact (k t p).1

def gate (d : Bool) : Tm Γ (B ⇒ A) :=
  .lam (.lam (.app (.app (.var (.vs .vz)) (.app (control d) (.var .vz)))
    (.app (control (!d)) (.var .vz))))

def port (q : Tm Γ B) (d : Bool) : Tm Γ A := .app (gate d) q

def probe (q : Tm Γ B) : Tm Γ C :=
  join (.app (.app q one) one)
    (.app (port q true) (.app (port q false) two))

def valid (q : Tm [] B) := Conv (probe q) one

theorem starts (q : Tm [] B) (h : valid q) (d : Bool) : neutral (port q d) := by
  have e : Conv (.app (port q d) one) (.app (.app q one) one) := by
    apply by_eval
    intro g
    cases d <;> rfl
  exact e.trans ((join_one _ _).mp h).1

theorem resets (q : Tm [] B) (h : valid q) :
    ∃ d, ∀ t, positiveC t → Conv (.app (port q d) t) one := by
  rcases propagate _ (starts q h true) with k|k
  · exact ⟨true,k⟩
  rcases propagate _ (starts q h false) with l|l
  · exact ⟨false,l⟩
  have a := l two ⟨1,.refl _⟩
  have y := a.2 ((k _ a.1).2 ((join_one _ _).mp h).2)
  cases y.same_nf

theorem at_two (d : Bool) : Conv (Γ := []) (.app (control d) two) (scale d) := by
  cases d <;> exact conv_iff.mpr rfl

theorem port_bit (d e : Bool) :
    Conv (Γ := []) (.app (port (bit d) e) two) (scale (if d then e else !e)) := by
  have p : Conv (Γ := []) (.app (port (bit d) e) two)
      (.app (.app (bit d) (.app (control e) two)) (.app (control (!e)) two)) := by
    apply by_eval
    intro g
    cases e <;> rfl
  exact p.trans ((Conv.app (Conv.app (.refl _) (at_two e)) (at_two (!e))).trans
    (pick _ _ _))

theorem passes (d : Bool) : Conv (.app (port (bit d) d) two) (two (Γ := [])) := by
  cases d <;> exact port_bit _ _

theorem misses (d : Bool) : Conv (.app (port (bit d) (!d)) two) (one (Γ := [])) := by
  cases d <;> exact port_bit _ _

theorem bit_valid (d : Bool) : valid (bit d) := by
  apply (join_one _ _).mpr
  constructor
  · cases d <;> exact conv_iff.mpr rfl
  · cases d with
    | false => exact (Conv.app (.refl _) (passes false)).trans (misses false)
    | true =>
      refine (Conv.app (Conv.refl (port (bit true) true)) (misses true)).trans ?_
      apply by_eval
      intro g
      rfl

theorem same (t : Tm Γ a) : Cellular.Tracks t t :=
  fun i c v w h => Cellular.same c i t v w h

theorem apply_tracks {f g : Tm Γ (a ⇒ b)} {s t : Tm Γ a}
    (p : Cellular.Tracks f g) (q : Cellular.Tracks s t) :
    Cellular.Tracks (.app f s) (.app g t) :=
  fun i c v w h => p i c v w h (Cellular.give c s v) (Cellular.give c t w) (q i c v w h)

theorem lam_tracks {s t : Tm (a :: Γ) b} (h : Cellular.Tracks s t) :
    Cellular.Tracks (.lam s) (.lam t) := by
  intro i c v w k x y r
  rw [Cellular.lam_value,Cellular.lam_value]
  exact h i c _ _ (Cellular.raise k r)

theorem gate_tracks (d e : Bool) : Cellular.Tracks (Γ := Γ) (gate d) (gate e) :=
  lam_tracks (lam_tracks (apply_tracks (apply_tracks (same _)
    (apply_tracks (control_tracks d e) (same _))) (apply_tracks (control_tracks (!d) (!e)) (same _))))

end Matching.Adversary.Branch

/-! A successful body and a family of alternatives in the same
cellular class. Each alternative fails on one canonical path. -/
namespace Matching.Adversary.Branch

open Trim Hidden Powers

abbrev Path (n : Nat) := Fin n → Bool
abbrev Scope (n : Nat) := inputs n []

variable {Δ : Ctx} {n : Nat}

def tail (u : Path (n+1)) : Path n := fun j => u j.succ
def drop (σ : Sub (Scope (n+1)) Δ) : Sub (Scope n) Δ := fun j => σ (.vs j)

def guards : (n : Nat) → Tm (Scope n) C
  | 0 => one
  | n+1 => join (probe (.var .vz)) (ren shift (guards n))

def flow : {n : Nat} → Path n → Bool → Tm (Scope n) C
  | 0, _, s => scale s
  | n+1, u, s => .app (port (.var .vz) (u 0))
      (ren shift (flow (n := n) (tail u) s))

def body (u : Path n) (s : Bool) : Tm (Scope n) C := join (guards n) (flow u s)

def base (n : Nat) : Tm (Scope n) C := body (fun _ => true) false

def change (u : Path n) : Tm (Scope n) C := body u true

def test (σ : Sub (Scope n) []) (t : Tm (Scope n) C) := Conv (sub σ t) one

theorem flow_zero (σ : Sub (Scope 0) Δ) (u : Path 0) (s : Bool) :
    sub σ (flow u s) = scale s := by cases s <;> rfl

theorem flow_succ (σ : Sub (Scope (n+1)) Δ) (u : Path (n+1)) (s : Bool) :
    sub σ (flow u s) = .app (port (σ .vz) (u 0)) (sub (drop σ) (flow (tail u) s)) := by
  erw [flow,sub,sub_ren]
  cases u 0 <;> rfl

theorem guards_succ (σ : Sub (Scope (n+1)) []) :
    test σ (guards (n+1)) ↔ valid (σ .vz) ∧ test (drop σ) (guards n) := by
  unfold test
  erw [guards,join,sub,sub_ren]
  exact join_one _ _

theorem body_iff (σ : Sub (Scope n) []) (u : Path n) (s : Bool) :
    test σ (body u s) ↔ test σ (guards n) ∧ test σ (flow u s) := join_one _ _

theorem running (σ : Sub (Scope n) []) (h : test σ (guards n)) (u : Path n) (s : Bool) :
    positiveC (sub σ (flow u s)) := by
  induction n with
  | zero =>
    rw [flow_zero]
    cases s
    · exact ⟨0,.refl _⟩
    · exact ⟨1,.refl _⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := (guards_succ _).mp h
    rw [flow_succ]
    exact preserves _ (starts _ a _) _ (ih _ b _)

theorem safe (σ : Sub (Scope n) []) (h : test σ (guards n)) (u : Path n) :
    test σ (flow u false) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    obtain ⟨a,b⟩ := (guards_succ _).mp h
    rw [test,flow_succ]
    exact (Conv.app (.refl _) (ih _ b _)).trans (starts _ a _)

theorem base_iff (σ : Sub (Scope n) []) : test σ (base n) ↔ test σ (guards n) := by
  rw [base,body_iff]
  exact ⟨And.left,fun h => ⟨h,safe _ h _⟩⟩

theorem standard (u : Path n) : test (supply u empty) (base n) := by
  rw [base_iff]
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [guards_succ]
    exact ⟨bit_valid (u 0),ih (tail u)⟩

theorem double (u : Path n) : Conv (sub (supply u empty) (flow u true)) (two (Γ := [])) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [flow_succ]
    exact (Conv.app (.refl _) (ih (tail u))).trans (passes _)

theorem reject (u : Path n) : ¬ test (supply u empty) (change u) := by
  intro h
  have r := ((body_iff _ _ _).mp h).2
  cases ((double u).symm.trans r).same_nf

end Matching.Adversary.Branch

/-! How much one test can see, for an arbitrary supply at each position.
No assumption that the supply consists of the two intended bits. -/
namespace Matching.Adversary.Branch

open Trim Hidden Powers

variable {n : Nat} {Δ Γ : Ctx} {a : Ty}

theorem head_fails (σ : Sub (Scope (n+1)) []) (h : test σ (guards (n+1)))
    (u : Path (n+1)) (f : ¬ test σ (flow u true)) :
    ¬ test (drop σ) (flow (tail u) true) := by
  intro e
  apply f
  rw [test,flow_succ]
  exact (Conv.app (.refl _) e).trans (starts _ ((guards_succ _).mp h).1 _)

theorem one_flow (σ : Sub (Scope n) []) (h : test σ (guards n))
    (u v : Path n) (a : ¬ test σ (flow u true)) (b : ¬ test σ (flow v true)) : u = v := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨p,q⟩ := (guards_succ _).mp h
    obtain ⟨d,r⟩ := resets _ p
    have k (t : Path (n+1)) (l : ¬ test σ (flow t true)) : t 0 ≠ d := by
      intro e
      apply l
      rw [test,flow_succ,e]
      exact r _ (running _ q _ _)
    have bin : ∀ i j z : Bool, i ≠ z → j ≠ z → i = j := by decide
    have first := bin _ _ d (k u a) (k v b)
    have last := ih _ q _ _ (head_fails _ h u a) (head_fails _ h v b)
    funext j
    cases j using Fin.cases with
    | zero => exact first
    | succ j => exact congrFun last j

/-- A closed substitution accepting the base can reject at most one change. -/
theorem at_most_one (σ : Sub (Scope n) []) (h : test σ (base n))
    (u v : Path n) (a : ¬ test σ (change u)) (b : ¬ test σ (change v)) : u = v := by
  have p := (base_iff _).mp h
  exact one_flow _ p u v (fun l => a ((body_iff _ _ _).mpr ⟨p,l⟩))
    (fun l => b ((body_iff _ _ _).mpr ⟨p,l⟩))

theorem canonical (u v : Path n) : test (supply u empty) (change v) ↔ u ≠ v := by
  constructor
  · intro h e
    subst v
    exact reject _ h
  · intro e
    apply Classical.byContradiction
    exact fun h => e (at_most_one _ (standard _) _ _ (reject _) h)

theorem flow_tracks (σ : Sub (Scope n) Δ) (u v : Path n) (s t : Bool) :
    Cellular.Tracks (sub σ (flow u s)) (sub σ (flow v t)) := by
  induction n with
  | zero => rw [flow_zero,flow_zero]; exact scale_tracks _ _
  | succ n ih =>
    rw [flow_succ,flow_succ]
    exact apply_tracks (apply_tracks (gate_tracks _ _) (same _)) (ih _ _ _)

theorem variants (σ : Sub (Scope n) Δ) (u : Path n) :
    Cellular.Tracks (sub σ (base n)) (sub σ (change u)) :=
  apply_tracks (same _) (flow_tracks σ _ _ _ _)

/-- Even a context using the body any number of times cannot reject
a change at a terminal result. The supply itself can be open. -/
theorem leaves (σ : Sub (Scope n) Δ) (τ : Sub Γ Δ) (v : Tm (C :: Γ) a) (u : Path n)
    (h : Cellular.terminal (nf (sub (push (sub σ (base n)) τ) v)) = true) :
    Conv (sub (push (sub σ (base n)) τ) v) (sub (push (sub σ (change u)) τ) v) := by
  refine conv_iff.mpr (Cellular.observed _ _ (Cellular.better_term ?_ v) h)
  intro _ i
  cases i with
  | vz => exact variants σ u
  | vs i => exact same _

end Matching.Adversary.Branch

/-! One fixed order-seven interpolation problem. Each additional call
in a proposed answer quantifies over one more hidden bit. -/
namespace Matching.Adversary.Branch

open Trim Hidden Powers

abbrev Y := (B ⇒ C) ⇒ C
abbrev Unknown := Y ⇒ C
abbrev Open (n : Nat) := inputs n [Y]

variable {Γ Δ : Ctx} {a b : Ty} {n : Nat}

def both : Tm Γ Y := .lam (join (.app (.var .vz) (bit true)) (.app (.var .vz) (bit false)))

def fixed : Problem := ⟨[Unknown],C,.app (.var .vz) both,one⟩

theorem order : Unknown.order = 7 := rfl

theorem both_iff (k : Tm [] (B ⇒ C)) :
    Conv (.app both k) one ↔ ∀ d, Conv (.app k (bit d)) one := by
  have w : Conv (.app both k) (join (.app k (bit true)) (.app k (bit false))) :=
    .beta _ _
  have eq := join_one (.app k (bit true)) (.app k (bit false))
  constructor
  · intro h d
    have v := eq.mp (w.symm.trans h)
    cases d
    · exact v.2
    · exact v.1
  · intro h
    exact w.trans (eq.mpr ⟨h true,h false⟩)

def extra : {n : Nat} → Ren (Scope n) (Open n)
  | _+1, _, .vz => .vz
  | n+1, _, .vs j => .vs (extra (n := n) j)

def host : (n : Nat) → Var (Open n) Y
  | 0 => .vz
  | n+1 => .vs (host n)

def row (u : Path n) : Sub (Open n) [] := supply u (push both empty)

theorem host_row (u : Path n) : row u (host n) = both := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (tail u)

theorem extra_row (u : Path n) (j : Var (Scope n) a) :
    row u (extra j) = supply u empty j := by
  induction n with
  | zero => cases j
  | succ n ih =>
    cases j with
    | vz => rfl
    | vs j => exact ih (tail u) j

theorem lam_row (σ : Sub Γ Δ) (t : Tm (a :: Γ) b) (v : Tm Δ a) :
    Conv (.app (sub σ (.lam t)) v) (sub (push v σ) t) := by
  apply (Conv.beta _ _).trans
  rw [sub_sub]
  apply sub_congr
  intro _ i
  cases i with
  | vz => exact .refl _
  | vs i => rw [slift,sub_ren]; exact (sub_id (σ i)) ▸ Conv.refl _

def calls : {n : Nat} → Tm (Open n) C → Tm [Y] C
  | 0, t => t
  | n+1, t => calls (n := n) (.app (.var (host n)) (.lam t))

def candidate (t : Tm (Scope n) C) : Tm [] Unknown := .lam (calls (ren extra t))

theorem step (u : Path n) (t : Tm (Open (n+1)) C) :
    Conv (sub (row u) (.app (.var (host n)) (.lam t))) one ↔
      ∀ d, Conv (sub (row (prepend d u)) t) one := by
  erw [sub,sub,host_row,both_iff]
  have k (d : Bool) : Conv (.app (sub (row u) (.lam t)) (bit d))
      (sub (row (prepend d u)) t) := lam_row _ _ _
  exact ⟨fun h d => (k d).symm.trans (h d),fun h d => (k d).trans (h d)⟩

theorem all_rows (t : Tm (Open n) C) :
    Conv (sub (single both) (calls t)) one ↔ ∀ u, Conv (sub (row u) t) one := by
  induction n with
  | zero =>
    have r (u : Path 0) : @row 0 u = @single [] Y both := by
      funext _ i
      cases i with
      | vz => rfl
      | vs i => cases i
    simp only [r,calls]
    exact ⟨fun p _ => p,fun h => h Fin.elim0⟩
  | succ n ih =>
    rw [calls,ih]
    constructor
    · intro h u
      have e : prepend (u 0) (tail u) = u := by
        funext j
        cases j using Fin.cases <;> rfl
      have p := (step _ t).mp (h (tail u)) (u 0)
      rwa [e] at p
    · exact fun h u => (step u t).mpr (fun d => h _)

def wins (t : Tm (Scope n) C) := Solves fixed (push (candidate t) empty)

theorem fixed_iff (t : Tm (Scope n) C) :
    wins t ↔ ∀ u : Path n, test (supply u empty) t := by
  have b := Conv.beta (calls (ren extra t)) (both (Γ := []))
  have e : wins t ↔ Conv (sub (single both) (calls (ren extra t))) one :=
    ⟨fun p => b.symm.trans p,fun q => b.trans q⟩
  rw [e,all_rows]
  apply forall_congr'
  intro u
  rw [sub_ren,test]
  have h : (fun {c} (j : Var (Scope n) c) => row u (extra j)) = @supply [] [] n u empty := by
    funext _ j
    exact extra_row _ _
  rw [h]

theorem base_wins (n : Nat) : wins (base n) := (fixed_iff _).mpr standard

theorem change_loses (u : Path n) : ¬ wins (change u) := fun h =>
  reject u ((fixed_iff _).mp h u)

theorem trivial_solution : Solvable fixed :=
  ⟨push (.lam one : Tm [] Unknown) empty,Conv.beta _ _⟩

end Matching.Adversary.Branch

/-! Exactly 2^n static tests for the base answer in a fixed problem.
The lower bound grants both positive and negative answers to tests,
and also grants the entire cellular equivalence class for free. -/
namespace Matching.Adversary.Branch

open Trim Hidden

variable {n : Nat}

def paths : (n : Nat) → List (Path n)
  | 0 => [Fin.elim0]
  | n+1 => (paths n).map (prepend true) ++ (paths n).map (prepend false)

theorem enumerates (u : Path n) : u ∈ paths n := by
  induction n with
  | zero =>
    have e : u = Fin.elim0 := by funext j; exact Fin.elim0 j
    rw [e,paths]
    exact .head _
  | succ n ih =>
    have e : prepend (u 0) (tail u) = u := by funext j; cases j using Fin.cases <;> rfl
    rw [paths,List.mem_append]
    cases h : u 0 <;> rw [h] at e
    · exact Or.inr (List.mem_map.mpr ⟨_,ih _,e⟩)
    · exact Or.inl (List.mem_map.mpr ⟨_,ih _,e⟩)

theorem size (n : Nat) : (paths n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [paths,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ,Nat.mul_two]

theorem distinct (n : Nat) : (paths n).Nodup := by
  induction n with
  | zero => simp [paths]
  | succ n ih =>
    have k (d : Bool) : ((paths n).map (prepend d)).Nodup := by
      apply List.Pairwise.map _ _ ih
      intro u v h e
      exact h (funext fun j => congrFun e j.succ)
    rw [paths,List.nodup_append]
    refine ⟨k _,k _,?_⟩
    intro a p b q e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp p
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp q
    exact Bool.false_ne_true (congrFun e 0).symm

structure Sample (n : Nat) where
  give : Sub (Scope n) []

def rows (n : Nat) : List (Sample n) :=
  (paths n).map (fun u => ⟨supply u empty⟩)

theorem sufficient (n : Nat) :
    (rows n).length = 2^n ∧
    ∀ t : Tm (Scope n) C, wins t ↔ ∀ r ∈ rows n, test r.give t := by
  constructor
  · rw [rows,List.length_map,size]
  · intro t
    rw [fixed_iff,rows,List.forall_mem_map]
    exact ⟨fun h u _ => h u,fun h u => h u (enumerates u)⟩

def equivalent (t v : Tm (Scope n) C) := Cellular.Tracks t v ∧ Cellular.Tracks v t

theorem invisible (u : Path n) : equivalent (base n) (change u) := by
  have p := variants (vars (Γ := Scope n)) u
  have q : Cellular.Tracks (sub vars (change u)) (sub vars (base n)) :=
    apply_tracks (same _) (flow_tracks vars _ _ _ _)
  rw [sub_id,sub_id] at p q
  exact ⟨p,q⟩

def forces (rs : List (Sample n)) :=
  ∀ t : Tm (Scope n) C, equivalent (base n) t →
    (∀ r ∈ rs, test r.give (base n) ↔ test r.give t) → wins t

/-- Any list that recognizes success on the transcript for the base
answer needs a separate row for each path, even with arbitrary B inputs. -/
theorem necessary (rs : List (Sample n)) (h : forces rs) : 2^n ≤ rs.length := by
  have k (u : Path n) : ∃ r ∈ rs, test r.give (base n) ∧ ¬ test r.give (change u) := by
    apply Classical.byContradiction
    intro e
    apply change_loses u
    refine h _ (invisible u) ?_
    intro r m
    constructor
    · intro p
      exact Classical.byContradiction (fun q => e ⟨r,m,p,q⟩)
    · intro p
      exact (base_iff _).mpr ((body_iff _ _ _).mp p).1
  let f (u : Path n) := Classical.choose (k u)
  have fact (u : Path n) : f u ∈ rs ∧ test (f u).give (base n) ∧ ¬ test (f u).give (change u) :=
    Classical.choose_spec (k u)
  have d : ((paths n).map f).Nodup := by
    apply List.Pairwise.map _ _ (distinct n)
    intro u v p e
    have m : ¬ test (f u).give (change v) := by rw [e]; exact (fact v).2.2
    exact p (at_most_one _ (fact u).2.1 u v (fact u).2.2 m)
  have sublist : (paths n).map f ⊆ rs := by
    intro r m
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    exact (fact u).1
  simpa only [List.length_map,size] using d.length_le_of_subset sublist

theorem exact_count (n : Nat) :
    ∃ rs : List (Sample n), rs.length = 2^n ∧ forces rs := by
  obtain ⟨m,k⟩ := sufficient n
  refine ⟨rows n,m,fun t _ p => (k t).mpr ?_⟩
  exact fun r h => (p r h).mp ((k _).mp (base_wins n) r h)

end Matching.Adversary.Branch
