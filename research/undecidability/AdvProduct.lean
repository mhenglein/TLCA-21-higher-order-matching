import AdvRows

/-! # Polynomial calibration, products and composition -/

/-! An exact non-rectangular success set on pure, terminally indistinguishable
arguments. No external name occurs in either varying input. -/
namespace Matching.Adversary.Trim

open Cellular (Tracks)

variable {Γ Δ : Ctx} {a : Ty}

def I : Tm Γ A := .lam (.var .vz)

/-- N p f x = p (fun _ => f (p id x)) x. -/
def N : Tm Γ A :=
  .lam (.lam (.lam (.app (.app (.var (.vs (.vs .vz)))
    (.lam (.app (.var (.vs (.vs .vz))) (.app (.app (.var (.vs (.vs (.vs .vz))))
      (.lam (.var .vz))) (.var (.vs .vz)))))) (.var .vz))))

def one : Tm Γ C := .lam (.lam (.app (.var (.vs .vz)) (.var .vz)))
def two : Tm Γ C :=
  .lam (.lam (.app (.var (.vs .vz)) (.app (.var (.vs .vz)) (.var .vz))))

def control (b : Bool) : Tm Γ A := if b then I else N
def scale (b : Bool) : Tm Γ C := if b then two else one

def body : Body [o,C] 0 1 := .app (.app (.var (.vs (.vs .vz))) (.var .vz)) (.var (.vs .vz))

theorem control_tracks (d e : Bool) :
    Tracks (Γ := Γ) (control d) (control e) := by
  intro i c v w h
  intro p q rel f g cmp x y r
  have k (p : Cellular.D C) (f : Cellular.D U) (x : Cellular.D o) (a : Bool)
      (v : Cellular.Env Γ) :
      Cellular.value c (control a) v p.val f.val x.val = p.val f.val x.val := by
    cases a with
    | true => rfl
    | false =>
      exact same_bits c (Cellular.add f (Cellular.add x (Cellular.add p Cellular.nil))) body
  rw [k p f x d v,k q g y e w]
  exact rel f g cmp x y r

def twice : Body [o] 0 1 := .app (.var .vz) (.app (.var .vz) (.var (.vs .vz)))

theorem scale_tracks (d e : Bool) : Tracks (Γ := Γ) (scale d) (scale e) := by
  intro i c v w h f g cmp x y r
  have k (f : Cellular.D U) (x : Cellular.D o) (a : Bool) (v : Cellular.Env Γ) :
      Cellular.value c (scale a) v f.val x.val = f.val x.val := by
    cases a with
    | false => rfl
    | true => exact (same_bits c (Cellular.add f (Cellular.add x Cellular.nil)) twice).symm
  rw [k f x d v,k g y e w]
  exact cmp x y r

def trial (d e : Bool) : Sub [A,C] Γ := push (control d) (push (scale e) empty)

/-- The surrounding term may use either input any number of times.
All other parameters have the same arbitrary substitution in both runs. -/
theorem leaves (d e f g : Bool) (σ : Sub Γ Δ) (t : Tm (A :: C :: Γ) a)
    (l : Cellular.terminal (nf (sub (push (control d) (push (scale e) σ)) t)) = true) :
    Conv (sub (push (control d) (push (scale e) σ)) t)
      (sub (push (control f) (push (scale g) σ)) t) := by
  apply conv_iff.mpr
  refine Cellular.observed _ _ (Cellular.better_term ?_ _) l
  intro _ x
  cases x with
  | vz => exact control_tracks _ _
  | vs x =>
    cases x with
    | vz => exact scale_tracks _ _
    | vs x => exact fun i c v w h => Cellular.same c i _ v w h

def test : Tm [A,C] o := .app (.app (.app (.var .vz) (.var (.vs .vz))) (.con 1)) (.con 2)
def target : Tm [] o := .app (.con 1) (.con (a := o) 2)

/-- Success is NAND. Exactly the (I, two) corner fails. -/
theorem table (d e : Bool) :
    Conv (sub (trial d e) test) target ↔ (d && e) = false := by
  rw [conv_iff]
  cases d <;> cases e
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · exact ⟨(fun h => by cases h),(fun h => by cases h)⟩

end Matching.Adversary.Trim

/-! Polynomials in positive Church inputs. Only addition and
multiplication by a coordinate are needed. -/
namespace Matching.Adversary.Powers

variable {J : Type}

/-- A coordinate x j codes the positive integer x j + 1. -/
abbrev Point (J : Type) := J → Nat

def ones : Point J := fun _ => 0
def twos : Point J := fun _ => 1

inductive Poly (J : Type) where
  | zero
  | one
  | plus (p q : Poly J)
  | times (j : J) (p : Poly J)

def weight : Poly J → Point J → Nat
  | .zero, _ => 0
  | .one, _ => 1
  | .plus p q, x => weight p x + weight q x
  | .times j p, x => (x j + 1) * weight p x

def product : List J → Point J → Nat
  | [], _ => 1
  | j :: js, x => (x j + 1) * product js x

theorem empty_weight {p : Poly J} (h : weight p ones = 0) (x : Point J) :
    weight p x = 0 := by
  induction p with
  | zero => rfl
  | one => cases h
  | plus p q left right =>
    rw [weight] at h
    rw [weight,left (by omega),right (by omega)]
  | times j p ih =>
    simp [weight,ones] at h
    rw [weight,ih h,Nat.mul_zero]

theorem one_weight {p : Poly J} (h : weight p ones = 1) :
    ∃ js, ∀ x, weight p x = product js x := by
  induction p with
  | zero => cases h
  | one => exact ⟨[],fun _ => rfl⟩
  | plus p q left right =>
    rw [weight] at h
    by_cases e : weight p ones = 0
    · obtain ⟨js,f⟩ := right (by omega)
      exact ⟨js,fun x => by rw [weight,empty_weight e,Nat.zero_add,f]⟩
    · obtain ⟨js,f⟩ := left (by omega)
      have r : weight q ones = 0 := by omega
      exact ⟨js,fun x => by rw [weight,empty_weight r,Nat.add_zero,f]⟩
  | times j p ih =>
    have e : weight p ones = 1 := by simpa [weight,ones] using h
    obtain ⟨js,f⟩ := ih e
    exact ⟨j :: js,fun x => by rw [weight,f,product]⟩

theorem positive (js : List J) (x : Point J) : 0 < product js x := by
  induction js with
  | nil => exact Nat.lt_succ_self 0
  | cons i _ ih => exact Nat.mul_pos (Nat.succ_pos (x i)) ih

theorem unique {js : List J} (h : product js twos = 2) : ∃ j, js = [j] := by
  cases js with
  | nil => cases h
  | cons j js =>
    cases js with
    | nil => exact ⟨j,rfl⟩
    | cons k rest =>
      have e := positive rest twos
      change 2 * (2 * product rest twos) = 2 at h
      omega

end Matching.Adversary.Powers

/-! A tape of independent ground inputs allows one fresh coordinate
when testing a unary function. World maps are reindexings of the tape. -/
namespace Matching.Adversary.Powers

open Trim

abbrev Family (J : Type) (a : Ty) := Point J → Tape → Model a

variable {J : Type} {Γ : Ctx} {a : Ty}

theorem offset_power (m n : Nat) (v) :
    power (offset n) m v = offset (m * n) v := by
  induction m with
  | zero => rw [power,Nat.zero_mul,offset_zero]
  | succ m ih => rw [power,ih,offset_add,Nat.succ_mul,Nat.add_comm n]

def Ground (v : Point J → Tape → Option Nat) :=
  (∀ x e, v x e = none) ∨
    ∃ j p, ∀ x e, v x e = offset (weight p x) (e j)

def Good : (a : Ty) → Family J a → Prop
  | .atom _, v => Ground v
  | .arr a b, f => ∀ (ρ : Nat → Nat) (v : Family J a), Good a v →
      Good b (fun x e => f x (e ∘ ρ) (v x e))

theorem Good.rename {u : Family J a} (h : Good a u) (ρ : Nat → Nat) :
    Good a (fun x e => u x (e ∘ ρ)) := by
  cases a with
  | atom =>
    rcases h with k | ⟨j,p,k⟩
    · exact Or.inl (fun x e => k x _)
    · exact Or.inr ⟨ρ j,p,fun x e => k x _⟩
  | arr => exact fun τ v p => h (τ ∘ ρ) v p

theorem black_good (a : Ty) : Good (J := J) a (fun _ _ => black a) := by
  induction a with
  | atom => exact Or.inl fun _ _ => rfl
  | arr _ _ _ ih => exact fun _ _ _ => ih

theorem good_term (t : Tm Γ a) (v : Point J → Tape → Assignment Counts Γ)
    (h : ∀ {b} (j : Var Γ b), Good b (fun x e => v x e j)) :
    Good a (fun x e => eval dark (v x e) t) := by
  induction t with
  | var j => exact h j
  | con => exact black_good _
  | app _ _ f g => exact f v h id _ (g v h)
  | lam _ ih =>
    intro ρ u p
    apply ih (fun x e => extend (u x e) (v x (e ∘ ρ)))
    intro _ i
    cases i with
    | vz => exact p
    | vs i => exact (h i).rename ρ

theorem coordinate (j : Nat) : Good (J := J) o (fun _ e => e j) :=
  Or.inr ⟨j,.zero,fun _ _ => (offset_zero _).symm⟩

theorem Ground.move {v : Point J → Tape → Option Nat} (h : Ground v) (p : Poly J) :
    Ground (fun x e => offset (weight p x) (v x e)) := by
  rcases h with k | ⟨j,q,k⟩
  · exact Or.inl (fun x e => by dsimp only; rw [k]; rfl)
  · exact Or.inr ⟨j,.plus p q,fun x e => by dsimp only; rw [k,offset_add,weight]⟩

theorem next_good : Good (J := J) U (fun _ _ => up) := by
  intro _ v h
  have k : up = offset (weight (.one : Poly J) ones) := by
    funext t
    cases t <;> simp [offset,weight,up,Nat.add_comm]
  rw [k]
  exact Ground.move h .one

/-- A unary function either ignores its argument or adds the same
polynomial number of applications to it on every positive input. -/
theorem unary {v : Family J U} (h : Good U v) :
    (∃ w, Ground (J := J) w ∧ ∀ x e y, v x e y = w x e) ∨
      ∃ p, ∀ x e y, v x e y = offset (weight p x) y := by
  have k : Ground (fun x e => v x (e ∘ Nat.succ) (e 0)) := h Nat.succ _ (coordinate 0)
  rcases k with d | ⟨j,p,d⟩
  · exact Or.inl ⟨fun _ _ => none,Or.inl (fun _ _ => rfl),fun x e y => d x (front y e)⟩
  · cases j with
    | zero => exact Or.inr ⟨p,fun x e y => d x (front y e)⟩
    | succ j =>
      exact Or.inl ⟨_,Or.inr ⟨j,p,fun _ _ => rfl⟩,fun x e y => d x (front y e)⟩

theorem numeral_good (j : J) :
    Good C (fun x _ => count (x j + 1)) := by
  intro _ u h ρ v k
  have h' := h.rename ρ
  rcases unary h' with ⟨w,d,e⟩|⟨p,e⟩
  · have s : (fun x t => count (x j + 1) (u x (t ∘ ρ)) (v x t)) = w := by
      funext x t
      exact e x t _
    rw [s]
    exact d
  · have s : (fun x t => count (x j + 1) (u x (t ∘ ρ)) (v x t)) =
        (fun x t => offset (weight (.times j p) x) (v x t)) := by
      funext x t
      have l : u x (t ∘ ρ) = offset (weight p x) := funext (e x t)
      rw [l]
      exact offset_power _ _ _
    rw [s]
    exact Ground.move k _

end Matching.Adversary.Powers

/-! Two positive tests force a single uniform projection on all
positive Church numerals. No bound on the body or its auxiliary types. -/
namespace Matching.Adversary.Powers

open Trim

variable {J : Type} {Γ : Ctx}

abbrev AssignmentList (J : Type) (Γ : Ctx) := Point J → Sub Γ []

def Regular (s : AssignmentList J Γ) :=
  ∀ {a} (j : Var Γ a), Good a (fun x _ => eval dark nil (s x j))

theorem polynomial (s : AssignmentList J Γ) (h : Regular s) (t : Tm Γ C) :
    (∀ x, observe (sub (s x) t) = none) ∨
    ∃ p, ∀ x, observe (sub (s x) t) = some (weight p x) := by
  have v := good_term t (fun x _ {_} j => eval dark nil (s x j)) h
  have r : Ground (fun x e =>
      eval dark (fun j => eval dark nil (s x j)) t up (e 0)) :=
    v id _ next_good id _ (coordinate 0)
  rcases r with k | ⟨j,p,k⟩
  · left
    intro x
    rw [observe,eval_sub]
    exact k x (fun _ => some 0)
  · right
    refine ⟨p,?_⟩
    intro x
    rw [observe,eval_sub]
    exact (k x (fun _ => some 0)).trans (by simp [offset])

theorem monomial (s : AssignmentList J Γ) (h : Regular s) (t : Tm Γ C)
    (p : Conv (sub (s ones) t) one) :
    ∃ js, ∀ x, Conv (sub (s x) t) (numeral (product js x)) := by
  have a : observe (sub (s ones) t) = some 1 := recognize.mpr p
  rcases polynomial s h t with k | ⟨q,k⟩
  · rw [k] at a; cases a
  · have b := Option.some.inj ((k ones).symm.trans a)
    obtain ⟨js,r⟩ := one_weight b
    exact ⟨js,fun x => recognize.mp ((k x).trans (congrArg some (r x)))⟩

theorem projection (s : AssignmentList J Γ) (h : Regular s) (t : Tm Γ C)
    (p : Conv (sub (s ones) t) one) (q : Conv (sub (s twos) t) two) :
    ∃ j, ∀ x, Conv (sub (s x) t) (numeral (x j + 1)) := by
  obtain ⟨js,h⟩ := monomial s h t p
  have e : observe (sub (s twos) t) = some 2 := recognize.mpr q
  obtain ⟨j,rfl⟩ := unique (Option.some.inj ((recognize.mpr (h twos)).symm.trans e))
  exact ⟨j,fun x => by simpa [product] using h x⟩

def vector : Nat → Ctx
  | 0 => []
  | n+1 => C :: vector n

def actual : {n : Nat} → AssignmentList (Fin n) (vector n)
  | 0, _ => empty
  | n+1, x => push (numeral (x 0 + 1)) (actual (n := n) (fun i => x i.succ))

theorem vector_type (n : Nat) {a : Ty} (j : Var (vector n) a) : a = C := by
  induction n with
  | zero => cases j
  | succ n ih =>
    cases j with
    | vz => rfl
    | vs j => exact ih j

theorem vector_read (n : Nat) (j : Var (vector n) C) :
    ∃ i : Fin n, ∀ x, actual x j = numeral (x i + 1) := by
  induction n with
  | zero => cases j
  | succ n ih =>
    cases j with
    | vz => exact ⟨0,fun _ => rfl⟩
    | vs j =>
      obtain ⟨i,h⟩ := ih j
      exact ⟨i.succ,fun x => h (fun j => x j.succ)⟩

theorem actual_good (n : Nat) : Regular (actual (n := n)) := by
  intro a j
  have e := vector_type n j
  subst a
  obtain ⟨i,w⟩ := vector_read n j
  have k (m : Nat) : eval dark nil (numeral m) = count m :=
    funext fun f => funext (eval_numeral dark nil m f)
  simp only [w,k]
  exact numeral_good i

/-- For any arity, the same position is selected on the whole infinite
positive grid. Constants and higher-order subterms are allowed. -/
theorem calibrated {n : Nat} (t : Tm (vector n) C) :
    (Conv (sub (actual ones) t) one ∧ Conv (sub (actual twos) t) two) ↔
    ∃ i : Fin n, ∀ x, Conv (sub (actual x) t) (numeral (x i + 1)) := by
  constructor
  · exact fun ⟨p,q⟩ => projection actual (actual_good n) t p q
  · rintro ⟨i,h⟩
    exact ⟨h ones,h twos⟩

end Matching.Adversary.Powers

/-! At the target Church one, multiplication is an exact conjunction
on arbitrary closed terms, including those with rigid constants. -/
namespace Matching.Adversary.Powers

open Trim

variable {Γ : Ctx} {a : Ty}

theorem shape (t : Tm [] C) :
    (∀ y, eval dark nil t up y = none) ∨ ∃ n, Conv t (numeral n) := by
  have v := good_term (J := Unit) t (fun _ _ => nil) (fun i => nomatch i)
  have g : Ground (J := Unit) (fun _ e => eval dark nil t up (e 0)) :=
    v id _ next_good id _ (coordinate 0)
  rcases g with h | ⟨j,p,h⟩
  · exact Or.inl (fun y => h ones (fun _ => y))
  · exact Or.inr ⟨weight p ones,recognize.mp
      ((h ones (fun _ => some 0)).trans (by simp [offset]))⟩

def scaleBy (n : Nat) : (a : Ty) → Model a → Model a → Prop
  | .atom _, x, y => ∀ k, y = some k → ∃ i, x = some i ∧ i * n = k
  | .arr a b, f, g => ∀ x y, scaleBy n a x y → scaleBy n b (f x) (g y)

theorem black_scale (n : Nat) (a : Ty) : scaleBy n a (black a) (black a) := by
  induction a with
  | atom => exact fun _ h => nomatch h
  | arr _ _ _ ih => exact fun _ _ _ => ih

theorem term_scale (n : Nat) (t : Tm Γ a) (e g : Assignment Counts Γ)
    (h : ∀ {b} (j : Var Γ b), scaleBy n b (e j) (g j)) :
    scaleBy n a (eval dark e t) (eval dark g t) := by
  induction t with
  | var j => exact h j
  | con => exact black_scale _ _
  | app _ _ ih k => exact ih e g h _ _ (k e g h)
  | lam _ ih =>
    intro u v p
    apply ih (extend u e) (extend v g)
    intro _ j
    cases j with
    | vz => exact p
    | vs i => exact h i

theorem scaled (t : Tm [] C) :
    ∃ n, scaleBy n U up (eval dark nil t up) ∧ (n ≠ 0 → Conv t (numeral n)) := by
  rcases shape t with h|⟨n,h⟩
  · refine ⟨0,?_,fun k => (k rfl).elim⟩
    intro x y _ k e
    rw [h] at e
    cases e
  · refine ⟨n,?_,fun _ => h⟩
    intro x y r k e
    erw [h.semantic dark,eval_numeral] at e
    have f : up = offset 1 := by
      funext v
      cases v <;> simp [up,offset,Nat.add_comm]
    erw [f,offset_power,Nat.mul_one] at e
    cases y with
    | none => cases e
    | some j =>
      obtain ⟨i,rfl,rfl⟩ := r j rfl
      refine ⟨i+1,rfl,?_⟩
      exact (Nat.succ_mul _ _).trans ((Nat.add_comm _ _).trans (Option.some.inj e))

theorem factors {i n : Nat} (e : i * n = 1) : i = 1 ∧ n = 1 := by
  cases n with
  | zero => simp at e
  | succ n =>
    rw [Nat.mul_succ] at e
    have h : i = 1 := by
      cases i with
      | zero => simp at e
      | succ => omega
    rw [h,Nat.one_mul] at e
    exact ⟨h,by omega⟩

theorem join_one (s t : Tm [] C) : Conv (join s t) one ↔ Conv s one ∧ Conv t one := by
  constructor
  · intro h
    have p : observe (join s t) = some 1 := recognize.mpr h
    obtain ⟨n,r,u⟩ := scaled t
    have w : scaleBy n o (some 0) (some 0) := fun k e =>
      ⟨0,rfl,(Nat.zero_mul _).trans (Option.some.inj e)⟩
    obtain ⟨i,l,e⟩ := term_scale n s nil nil (fun j => nomatch j) _ _ r _ _ w 1 p
    obtain ⟨rfl,rfl⟩ := factors e
    exact ⟨recognize.mp l,u (by decide)⟩
  · rintro ⟨p,q⟩
    exact (Conv.app (Conv.app (.refl _) p) q).trans (conv_iff.mpr rfl)

end Matching.Adversary.Powers

/-! A closed C argument with no numeral value can be replaced by
Church one in every context that produced a numeral. -/
namespace Matching.Adversary.Powers

open Trim

variable {a : Ty} {Γ : Ctx}

def compare (P : Nat → Prop) : (a : Ty) → Model a → Model a → Prop
  | .atom _, x, y => x = none → ∀ n, y = some n → P n
  | .arr a b, f, g => ∀ x y, compare P a x y → compare P b (f x) (g y)

theorem black_compare (P : Nat → Prop) (a : Ty) : compare P a (black a) (black a) := by
  induction a with
  | atom => exact fun _ _ h => nomatch h
  | arr _ _ _ ih => exact fun _ _ _ => ih

theorem compare_term (P : Nat → Prop) (t : Tm Γ a) (e g : Assignment Counts Γ)
    (h : ∀ {b} (j : Var Γ b), compare P b (e j) (g j)) :
    compare P a (eval dark e t) (eval dark g t) := by
  induction t with
  | var j => exact h j
  | con => exact black_compare _ _
  | app _ _ ih k => exact ih e g h _ _ (k e g h)
  | lam _ ih =>
    intro u v p
    apply ih (extend u e) (extend v g)
    intro _ j
    cases j with
    | vz => exact p
    | vs i => exact h i

/-- The second counter can recover from failure of the first one
only by applying a function that discards its argument. -/
theorem recover (t : Tm [] C) (h : observe t = none) (f : Spine → Spine) (x : Spine) :
    measures f x C (eval dark nil t) (eval rigid reflectVars (one (Γ := []))) := by
  intro p g r a b _ n m
  let P (i : Nat) := ∀ z, g z = power f i x
  have k : compare P U up p := by
    intro v w s e j u
    have d : v = none := by cases v with
      | none => rfl
      | some => cases e
    cases w with
    | none => exact fun z => r none z (fun _ h => nomatch h) j u
    | some i =>
      have l := s d i rfl
      have q := r (some i) (power f i x) (fun _ h => by cases h; rfl) j u
      exact fun z => (l z).trans ((l _).symm.trans q)
  have init : compare P o (some 0) a := fun h => nomatch h
  exact compare_term P t nil nil (fun i => nomatch i) _ _ k _ _ init h n m b

/-- No restrictions on the closed context or its use of the argument. -/
theorem erase (e : Tm [] A) (t : Tm [] C) (h : observe t = none) {n : Nat}
    (p : Conv (.app e t) (numeral n)) : Conv (.app e one) (numeral n) := by
  apply conv_iff.mpr
  have r : eval rigid reflectVars (.app e one) =
      eval rigid reflectVars (numeral (Γ := []) n) := by
    funext f x
    erw [eval_numeral]
    have s : measures f x U up f := by
      intro y z q k m
      cases y with
      | none => cases m
      | some j =>
        change some (j+1) = some k at m
        cases m
        exact congrArg f (q j rfl)
    have b : measures f x o (some 0) x := fun j v => by cases v; rfl
    exact measures_term e nil reflectVars (f := f) (x := x) (fun i => nomatch i)
      _ _ (recover t h f x) _ _ s _ _ b n (recognize.mpr p)
  unfold nf
  rw [r]

end Matching.Adversary.Powers

/-! Two tests on a composite force the same tests on each factor.
In particular there is no cancellation through a non-numeral. -/
namespace Matching.Adversary.Powers

open Trim

variable {J : Type}

theorem minimum (p : Poly J) (x : Point J) : weight p ones ≤ weight p x := by
  induction p with
  | zero | one => exact Nat.le_refl _
  | plus _ _ a b => exact Nat.add_le_add a b
  | times j p h =>
    change 1 * weight p ones ≤ (x j + 1) * weight p x
    rw [Nat.one_mul,Nat.succ_mul]
    omega

theorem big (j : J) (js : List J) (m : Nat) :
    m + 1 ≤ product (j :: js) (fun _ => m) := by
  have e := Nat.mul_le_mul_left (m+1) (positive js (fun _ => m))
  rw [Nat.mul_one] at e
  exact e

theorem reflect_pair {p : Poly J} {m n : Nat}
    (h : weight p (fun _ => m) = 1) (k : weight p (fun _ => n) = 2) :
    m = 0 ∧ n = 1 := by
  have e : weight p ones = 1 := by
    have i := minimum p (fun _ => m)
    by_cases q : weight p ones = 0
    · rw [empty_weight q] at h; cases h
    · omega
  obtain ⟨js,r⟩ := one_weight e
  cases js with
  | nil => rw [r,product] at k; cases k
  | cons j js =>
    have a := big j js m
    have b := big j js n
    rw [← r,h] at a
    rw [← r,k] at b
    have d : m ≠ n := by intro z; subst n; omega
    omega

theorem unary_poly (t : Tm [] A) :
    (∀ n, observe (.app t (numeral (n+1))) = none) ∨
    ∃ p : Poly Unit, ∀ n, observe (.app t (numeral (n+1))) = some (weight p (fun _ => n)) := by
  have v := good_term (J := Unit) t (fun _ _ => nil) (fun i => nomatch i)
  have g : Ground (J := Unit) (fun x e =>
      eval dark nil t (count (x () + 1)) up (e 0)) :=
    v id _ (numeral_good ()) id _ next_good id _ (coordinate 0)
  have a (n : Nat) : eval dark nil (numeral n) = count n :=
    funext fun f => funext (eval_numeral dark nil n f)
  rcases g with h | ⟨j,p,h⟩
  · left
    intro n
    rw [observe,eval,a]
    exact h (fun _ => n) (fun _ => some 0)
  · right
    refine ⟨p,fun n => ?_⟩
    rw [observe,eval,a]
    exact (h (fun _ => n) (fun _ => some 0)).trans (by simp [offset])

theorem lift_pair (e : Tm [] A) {m n : Nat}
    (p : Conv (.app e (numeral (m+1))) one) (q : Conv (.app e (numeral (n+1))) two) :
    m = 0 ∧ n = 1 := by
  have a : observe (.app e (numeral (m+1))) = some 1 := recognize.mpr p
  have b : observe (.app e (numeral (n+1))) = some 2 := recognize.mpr q
  rcases unary_poly e with h|⟨r,h⟩
  · rw [h] at a; cases a
  · exact reflect_pair (Option.some.inj ((h m).symm.trans a))
      (Option.some.inj ((h n).symm.trans b))

def fixes (e : Tm [] A) := Conv (.app e one) one ∧ Conv (.app e two) two

theorem pull_pair (e s : Tm [] A)
    (p : Conv (.app e (.app s one)) one) (q : Conv (.app e (.app s two)) two) :
    fixes s := by
  rcases unary_poly s with h | ⟨r,h⟩
  · have a := erase e _ (h 0) (n := 1) p
    have b := erase e _ (h 1) (n := 2) q
    cases (a.symm.trans b).same_nf
  · have a : Conv (.app s one) (numeral (weight r ones)) := recognize.mp (h 0)
    have b : Conv (.app s two) (numeral (weight r twos)) := recognize.mp (h 1)
    have x := (Conv.app (Conv.refl e) a.symm).trans p
    have y := (Conv.app (Conv.refl e) b.symm).trans q
    have pos : weight r ones ≠ 0 := by
      intro z
      rw [empty_weight z] at y
      rw [z] at x
      cases (x.symm.trans y).same_nf
    have pos' := minimum r twos
    obtain ⟨m,k⟩ := Nat.exists_eq_succ_of_ne_zero pos
    obtain ⟨n,l⟩ := Nat.exists_eq_succ_of_ne_zero (show weight r twos ≠ 0 by omega)
    rw [k] at a x
    rw [l] at b y
    obtain ⟨rfl,rfl⟩ := lift_pair e x y
    exact ⟨a,b⟩

theorem factors_fix (e s : Tm [] A) :
    (Conv (.app e (.app s one)) one ∧ Conv (.app e (.app s two)) two) ↔
      fixes e ∧ fixes s := by
  constructor
  · rintro ⟨p,q⟩
    have h := pull_pair e s p q
    exact ⟨⟨(Conv.app (.refl _) h.1.symm).trans p,(Conv.app (.refl _) h.2.symm).trans q⟩,h⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    exact ⟨(Conv.app (.refl _) c).trans a,(Conv.app (.refl _) d).trans b⟩

end Matching.Adversary.Powers

/-! One composite, two fixed tests, any finite list of arbitrary slots.
Their numbers of inputs may differ. -/
namespace Matching.Adversary.Powers

open Trim

def copies : {n : Nat} → Ren (vector n) [C]
  | _+1, _, .vz => .vz
  | n+1, _, .vs j => copies (n := n) j

def diagonal {n : Nat} (t : Tm (vector n) C) : Tm [] A := .lam (ren copies t)

theorem copies_eq {n : Nat} (m : Nat) {a : Ty} (i : Var (vector n) a) :
    single (numeral (Γ := []) (m+1)) (copies i) =
      actual (n := n) (fun _ => m) i := by
  induction n with
  | zero => cases i
  | succ n ih =>
    cases i with
    | vz => rfl
    | vs j => exact ih j

theorem diagonal_app {n : Nat} (t : Tm (vector n) C) (m : Nat) :
    Conv (.app (diagonal t) (numeral (m+1))) (sub (actual (fun _ => m)) t) := by
  apply (Conv.beta _ _).trans
  rw [sub_ren]
  exact sub_congr t _ _ (fun i => by rw [copies_eq]; exact .refl _)

def compose (e s : Tm [] A) : Tm [] A :=
  .lam (.app (sub empty e) (.app (sub empty s) (.var .vz)))

theorem compose_app (e s : Tm [] A) (t : Tm [] C) :
    Conv (.app (compose e s) t) (.app e (.app s t)) := by
  apply (Conv.beta _ _).trans
  rw [sub,sub,closed_sub,closed_sub]
  exact .refl _

theorem compose_fixes (e s : Tm [] A) : fixes (compose e s) ↔ fixes e ∧ fixes s := by
  rw [← factors_fix]
  exact ⟨fun h => ⟨(compose_app _ _ _).symm.trans h.1,(compose_app _ _ _).symm.trans h.2⟩,
    fun h => ⟨(compose_app _ _ _).trans h.1,(compose_app _ _ _).trans h.2⟩⟩

structure Slot where
  {arity : Nat}
  body : Tm (vector arity) C

def Slot.selects (s : Slot) :=
  ∃ i : Fin s.arity, ∀ x, Conv (sub (actual x) s.body) (numeral (x i + 1))

theorem slot_iff (s : Slot) : fixes (diagonal s.body) ↔ s.selects := by
  rw [Slot.selects,← calibrated]
  have p := diagonal_app s.body 0
  have q := diagonal_app s.body 1
  exact ⟨fun h => ⟨p.symm.trans h.1,q.symm.trans h.2⟩,
    fun h => ⟨p.trans h.1,q.trans h.2⟩⟩

def chain : List Slot → Tm [] A
  | [] => I
  | s :: ss => compose (diagonal s.body) (chain ss)

/-- There is one selected index for each slot, valid on every positive
input tuple at that slot. The slot need never be tested separately. -/
theorem two_tests (ss : List Slot) :
    fixes (chain ss) ↔ ∀ s ∈ ss, s.selects := by
  induction ss with
  | nil =>
    exact ⟨fun _ _ h => (nomatch h),fun _ => ⟨conv_iff.mpr rfl,conv_iff.mpr rfl⟩⟩
  | cons s ss ih => simp only [chain,compose_fixes,slot_iff,ih,List.forall_mem_cons]

def pack (t : Tm [] A) : Tm [] o :=
  consTest (.app t one) (consTest (.app t two) (.con 0))

def pair : Tm [] o := consTest one (consTest two (.con 0))

theorem single_equation (ss : List Slot) :
    Conv (pack (chain ss)) pair ↔ ∀ s ∈ ss, s.selects := by
  rw [← two_tests,pack,pair,cons_eq,cons_eq,fixes]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,.refl _⟩⟩

end Matching.Adversary.Powers
