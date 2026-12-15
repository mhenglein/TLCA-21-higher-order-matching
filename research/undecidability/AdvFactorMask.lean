import AdvFactor
import AdvCode

/-! # The guarded queue registers resist low-order encoding

A guard can pass a Boolean difference only if each input acts like
the identity at the observed point. In that case all choices of mask
give the same answer. This holds for every positive arity. -/

namespace Matching.Adversary.Factor

open Arena Arena.Code
open Trim (C U o)
open Probe (Box)
open Powers (numeral)
variable {d : Nat} {Γ Δ : Ctx}

/-- At a fixed ground point, multiply protected calls by composition. -/
def compose (p q : Bit C) : Bit C := fun f => p (q f)

def checkAt (p : Bit C) (z t : Bool) : Bool :=
  p id (p id (p id (p (fun _ => t) z)))

def protect : {d : Nat} → (Fin d → Bit C) → Bool → Bool → Bool
  | 0, _, _, t => t
  | _+1, x, z, t => checkAt (x 0) z (protect (fun i => x i.succ) z t)

def Through (z : Bool) (p : Bit C) :=
  Below C p p ∧ p id = id ∧ ∀ f, Below U f f → p f z = f z

theorem through_one (z : Bool) : Through z id := ⟨fun _ _ _ _ h => h,rfl,fun _ _ => rfl⟩

theorem Through.mul {p q : Bit C} {z : Bool} (hp : Through z p) (hq : Through z q) :
    Through z (compose p q) := by
  have m (f) (h : Below U f f) := hq.1 f f h h h
  refine ⟨fun f g l r d => hp.1 _ _ (m f l) (m g r) (hq.1 f g l r d),?_,?_⟩
  · change p (q id) = id
    rw [hq.2.1,hp.2.1]
  · intro f k
    exact (hp.2.2 _ (m f k)).trans (hq.2.2 _ k)

theorem through_check {p : Bit C} (hp : Below C p p) (z u v : Bool)
    (e : checkAt p z u ≠ checkAt p z v) : Through z p := by
  have hi : Below U id id := fun _ _ _ _ h => h
  have fixed : p id = id := by
    rcases unary_shape (hp _ _ hi hi hi) with h | ⟨b,h⟩
    · exact h
    · exact False.elim (e (by simp only [checkAt,h]))
  have m : Below U (fun t => p (fun _ => t) z) (fun t => p (fun _ => t) z) :=
    fun x y hx hy xy => hp (fun _ => x) (fun _ => y) (fun _ _ _ _ _ => hx)
      (fun _ _ _ _ _ => hy) (fun _ _ _ _ _ => xy) z z id id id
  have h : (fun t => p (fun _ => t) z) = id := by
    rcases unary_shape m with a | ⟨b,a⟩
    · exact a
    · exact False.elim (e (by
        simp only [checkAt,fixed,id_eq]
        exact (congrFun a u).trans (congrFun a v).symm))
  refine ⟨hp,fixed,fun f hf => ?_⟩
  rcases unary_shape hf with rfl | ⟨c,rfl⟩
  · exact congrFun fixed z
  · exact congrFun h c

theorem through_all {x : Fin d → Bit C} (h : ∀ i, Below C (x i) (x i))
    (z u v : Bool) (e : protect x z u ≠ protect x z v) (i) : Through z (x i) := by
  induction d with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero => exact through_check (h 0) z _ _ e
    | succ i => exact ih (x := fun j => x j.succ) (fun j => h _) (fun p =>
        e (congrArg (checkAt (x 0) z) p)) i

def masked (m : Mode (Fin d)) (i : Fin d) (x : Fin d → Bit C) : Bit C :=
  fold compose id (select m i id x) (List.finRange d)

theorem through_mask (m : Mode (Fin d)) (i : Fin d) {x : Fin d → Bit C}
    {z : Bool} (h : ∀ j, Through z (x j)) : Through z (masked m i x) := by
  unfold masked
  induction List.finRange d with
  | nil => exact through_one z
  | cons j l ih =>
    apply Through.mul _ ih
    unfold select
    by_cases w : Paths.bit m i j = true
    · erw [ite_eq_left w]
      exact h j
    · erw [ite_eq_right w]
      exact through_one z

def result (x : Fin d → Bit C) (p : Bit C) : Bit C :=
  fun f z => protect x z (p id (p f z))

theorem result_eq (m : Mode (Fin d)) (i : Fin d) {x : Fin d → Bit C}
    (h : ∀ j, Below C (x j) (x j)) (f : Bit U) (hf : Below U f f) (z : Bool) :
    result x (masked m i x) f z = protect x z (f z) := by
  apply Classical.byContradiction
  intro e
  have k := through_mask m i (through_all h z _ _ e)
  apply e
  unfold result
  rw [k.2.1,k.2.2 f hf]
  rfl

/- Evaluate the actual typed code at the Boolean interpretation. -/

def applyBox : {d : Nat} → Bit (Box d) → (Fin d → Bit C) → Bit C
  | 0, p, _ => p
  | _+1, p, x => applyBox (p (x 0)) (fun i => x i.succ)

theorem apply_supply (e : Assignment Bits Γ) (t : Tm Γ (Box d)) (x : Inputs d Γ) :
    eval white e (supply t x) = applyBox (eval white e t) (fun i => eval white e (x i)) := by
  induction d with
  | zero => rfl
  | succ k ih => exact ih (.app t (x 0)) (fun i => x i.succ)

theorem apply_pack (e : Assignment Bits Γ) (f : Body d Γ) (x : Fin d → Bit C) (p : Bit C)
    (h : ∀ {Δ} (ρ : Ren Γ Δ) (y : Inputs d Δ) (u : Assignment Bits Δ),
      (∀ {a} (i : Var Γ a), u (ρ i) = e i) → (∀ j, eval white u (y j) = x j) →
      eval white u (f ρ y) = p) : applyBox (eval white e (pack f)) x = p := by
  induction d generalizing Γ with
  | zero => exact h (fun i => i) Fin.elim0 e (fun _ => rfl) (fun i => i.elim0)
  | succ k ih =>
    refine ih (extend (a := C) (x 0) e)
      (fun ρ y => f (fun j => ρ (.vs j)) (Fin.cases (.var (ρ .vz)) y))
      (fun i => x i.succ) ?_
    intro Δ ρ y u l r
    refine h (fun j => ρ (.vs j)) (Fin.cases (.var (ρ .vz)) y) u (fun i => l (.vs i)) ?_
    intro j
    cases j using Fin.cases with
    | zero => exact l .vz
    | succ i => exact r i

theorem apply_marks (e : Assignment Bits Γ) (y : Inputs d Γ) (u : Tm Γ C)
    (f : Bit U) (z : Bool) :
    eval white e (marksTm y u) f z =
      protect (fun j => eval white e (y j)) z (eval white e u f z) := by
  induction d with
  | zero => rfl
  | succ k ih => exact congrArg (checkAt (eval white e (y 0)) z) (ih (fun j => y j.succ))

theorem apply_guard (e : Assignment Bits Γ) (t : Tm Γ (Box d)) (x : Fin d → Bit C) :
    applyBox (eval white e (guardTm t)) x = result x (applyBox (eval white e t) x) := by
  apply apply_pack
  intro Δ ρ y u k a
  have hv : (fun j => eval white u (y j)) = x := funext a
  have he : eval white u (ren ρ t) = eval white e t := by
    rw [eval_ren]
    congr 1
    funext b i
    exact k i
  funext f z
  erw [apply_marks u y _ f z]
  have hc (w : Tm Δ C) : eval white u (.app cleanTm w) f z =
      eval white u w id (eval white u w f z) := rfl
  erw [hc,apply_supply,he,hv]
  rfl

theorem apply_token (m : Mode (Fin d)) (i : Fin d) (x : Fin d → Bit C) :
    applyBox (eval white blank (tokenTm m i)) x = result x (masked m i x) := by
  rw [tokenTm,apply_guard]
  apply congrArg (result x)
  apply apply_pack
  intro Δ ρ y u _ a
  apply fold_related (r := fun t q => eval white u t = q) rfl
  · intro t s p q b c
    subst p q
    rfl
  · intro j
    unfold select
    by_cases k : Paths.bit m i j = true
    · erw [ite_eq_left k,ite_eq_left k]
      exact a j
    · erw [ite_eq_right k,ite_eq_right k]
      rfl

theorem below_boxes {p q w : Bit (Box d)} (h : Below (Box d) p q)
    (k : ∀ (x : Fin d → Bit C), (∀ j, Below C (x j) (x j)) →
      ∀ f, Below U f f → ∀ z, applyBox q x f z = applyBox w x f z) :
    Below (Box d) p w := by
  induction d with
  | zero =>
    intro f g hf hg e u v hu hv l
    have a : q g v = w g v := k Fin.elim0 (fun i => i.elim0) g hg v
    change p f u = true → w g v = true
    erw [← a]
    exact h f g hf hg e u v hu hv l
  | succ d ih =>
    intro x y hx hy xy
    refine ih (h x y hx hy xy) ?_
    intro v hv f a z
    let t : Fin (d+1) → Bit C := Fin.cases y v
    have s : ∀ i, Below C (t i) (t i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact hy
      | succ j => exact hv j
    exact k t s f a z

theorem token_below (m n : Mode (Fin d)) (i j : Fin d) :
    Below (Box d) (eval white blank (tokenTm m i)) (eval white blank (tokenTm n j)) := by
  have e : Rel blank blank := fun i => nomatch i
  apply below_boxes (below_term _ blank blank e e e)
  intro x h f hf z
  erw [apply_token,apply_token,result_eq _ _ h f hf z,result_eq _ _ h f hf z]

/-- The Boolean interpretation forgets both the mode and the slot. -/
theorem same_token (m n : Mode (Fin d)) (i j : Fin d) :
    Same (tokenTm m i) (tokenTm n j) :=
  ⟨token_below m n i j,token_below n m j i⟩

/- Exercise a chosen register input with one and two. All other
arguments stay at one. -/

open Probe (Level Pos number grades counts offer)
open Powers (dark nil count up)

def testBox (j : Fin d) : Tm [C,Box d] C :=
  supply (.var (.vs .vz)) (fun k => if k = j then .var .vz else numeral 1)

def inputs (j : Fin d) (b : Bool) : Fin d → Pos :=
  fun k => if k = j then ⟨sample b,by cases b <;> decide⟩ else number .one

def expected (m : Mode (Fin d)) (i j : Fin d) (b : Bool) : Nat :=
  if Paths.bit m i j then sample b else 1

theorem read_one (m : Mode (Fin d)) (i j : Fin d) (b : Bool) :
    offer (token m i) (counts (inputs j b)) = count (expected m i j b) := by
  let f := select m i Level.one (grades (inputs j b))
  have e : port m i (grades (inputs j b)) = f j := by
    apply fold_at (List.mem_finRange j) (List.nodup_finRange d)
    intro k _ ne
    unfold select
    split
    · simp only [grades,inputs,ite_eq_right ne]
      rfl
    · rfl
  have h := token_reads m i (inputs j b)
  rw [e] at h
  have a : (f j).num = expected m i j b ∧ (f j).num < 3 := by
    unfold f select grades inputs expected
    rw [ite_eq_left rfl]
    cases Paths.bit m i j <;> cases b <;> exact ⟨rfl,by decide⟩
  rw [h.small a.2,a.1]

def actual (m : Mode (Fin d)) (i j : Fin d) :=
  trials (push (tokenTm m i) empty) (testBox j)

theorem actual_eq (m : Mode (Fin d)) (i j : Fin d) (b : Bool) :
    actual m i j b = some (expected m i j b) := by
  let e := @useAt [Box d] (push (tokenTm m i) empty) b
  have h : (fun k => eval dark e (if k = j then .var .vz else numeral 1)) =
      counts (inputs j b) := by
    funext k
    by_cases eq : k = j
    · rw [ite_eq_left eq,counts,inputs,ite_eq_left eq]
      exact eval_n nil (sample b)
    · rw [ite_eq_right eq,counts,inputs,ite_eq_right eq]
      exact eval_n e 1
  have g : eval dark e (.var (.vs .vz)) = token m i := eval_token nil _ _
  rw [actual,trials_eq,testBox]
  erw [eval_supply e,g,h,read_one]
  unfold expected
  cases Paths.bit m i j <;> cases b <;> rfl

theorem switches (m : Mode (Fin d)) (i j : Fin d) :
    actual m i j false = actual m i j true ↔ Paths.bit m i j = false := by
  rw [actual_eq,actual_eq]
  cases e : Paths.bit m i j <;> simp [expected,e,sample]

/-- Two masks disagree at slot j. No encoding of their guarded terms
through types of order at most three can preserve even this one test.
The decoder may depend on the pair of masks and on the chosen slot. -/
theorem no_factor (m n : Mode (Fin d)) (i k j : Fin d)
    (hne : Paths.bit m i j ≠ Paths.bit n k j)
    (e : Sub Γ [Box d]) (low : ∀ {a}, Var Γ a → a.order ≤ 3) (t : Tm (C :: Γ) C) :
    ¬ ((∀ b, trials (encode (tokenTm m i) e) t b = actual m i j b) ∧
      (∀ b, trials (encode (tokenTm n k) e) t b = actual n k j b)) := by
  intro h
  have w := (same_token m n i k).factor e low t
  rw [h.1,h.1,h.2,h.2,switches,switches] at w
  apply hne
  cases a : Paths.bit m i j <;> cases b : Paths.bit n k j <;> simp_all

theorem no_high_low (i : Fin d)
    (e : Sub Γ [Box d]) (low : ∀ {a}, Var Γ a → a.order ≤ 3) (t : Tm (C :: Γ) C) :
    ¬ ((∀ b, trials (encode (tokenTm .high i) e) t b = some (sample b)) ∧
      (∀ b, trials (encode (tokenTm .low i) e) t b = some 1)) := by
  intro h
  apply no_factor .high .low i i i (by exact Bool.noConfusion) e low t
  exact ⟨fun b => (h.1 b).trans (actual_eq .high i i b).symm,
         fun b => (h.2 b).trans (actual_eq .low i i b).symm⟩

open Trim (A)

def invoke : Tm [C,A] C := .app (.var (.vs .vz)) (.var .vz)

theorem scalar (u : Tm [] (Box d)) (t : Tm [C,Box d] C) (b : Bool) :
    trials (encode u (push (.lam t) empty)) invoke b = trials (push u empty) t b := by
  rw [trials_eq,trials_eq]
  change eval dark nil (sub (push u empty) (.lam t)) (eval dark nil (numeral (sample b)))
    up (some 0) = _
  erw [eval_sub,eval]
  apply congrArg (fun e : Assignment Powers.Counts [C,Box d] => eval dark e t up (some 0))
  funext _ i
  cases i <;> rfl

/-- Exact minimum interface order, even for one selected slot. -/
def Realizes (m n : Mode (Fin d)) (i k j : Fin d) (r : Nat) : Prop :=
  ∃ (Γ : Ctx) (e : Sub Γ [Box d]) (t : Tm (C :: Γ) C),
    (∀ {a}, Var Γ a → a.order ≤ r) ∧
    (∀ b, trials (encode (tokenTm m i) e) t b = actual m i j b) ∧
    (∀ b, trials (encode (tokenTm n k) e) t b = actual n k j b)

theorem exact_order (m n : Mode (Fin d)) (i k j : Fin d)
    (hne : Paths.bit m i j ≠ Paths.bit n k j) (r : Nat) :
    Realizes m n i k j r ↔ 4 ≤ r := by
  constructor
  · rintro ⟨Γ,e,t,h,w⟩
    apply Nat.le_of_not_lt
    intro p
    exact no_factor m n i k j hne e (fun l => Nat.le_trans (h l) (Nat.le_of_lt_succ p)) t w
  · intro h
    refine ⟨[A],push (.lam (testBox j)) empty,invoke,?_,
      scalar (tokenTm m i) (testBox j),scalar (tokenTm n k) (testBox j)⟩
    intro a v
    cases v with
    | vz => exact h
    | vs v => cases v

end Matching.Adversary.Factor
