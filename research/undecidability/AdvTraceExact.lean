import AdvTraceWord
import AdvColourChoice

/-! # Classifying the Boolean tables of the switches -/

/-! Split at the first occurrence of a letter, uniformly in all
switch settings. Its prefix remains admissible. -/
namespace Matching.Adversary.Trace

variable {J : Type}

theorem same_emit (s : Bits J) (e d : Ops) (w : Word J) (x : Base)
    (h : ∀ i, has w i → e i = d i) : emit s e w x = emit s d w x := by
  induction w generalizing x with
  | empty => rfl
  | letter j => exact congrFun (h j rfl) x
  | seq a b p q =>
    rw [emit,emit,q _ (fun i k => h i (Or.inr k)),p _ (fun i k => h i (Or.inl k))]
  | gate i b p =>
    rw [emit,emit,p _ h]

structure Split (w : Word J) (i : Nat) (a b : Word J) : Prop where
  fine : Fine a
  fresh : ¬ has a i
  tail : inside b w
  atRun : ∀ s e x, emit s e w x = emit s e a (e i (emit s e b x))

theorem Split.append {w a b : Word J} {i : Nat} (h : Split w i a b) (r : Word J) :
    Split (.seq w r) i a (.seq b r) := by
  refine ⟨h.fine,h.fresh,?_,?_⟩
  · intro j k
    rcases k with p|q
    · exact Or.inl (h.tail _ p)
    · exact Or.inr q
  · intro s e x
    rw [emit,emit,h.atRun]

theorem Split.prepend {w a b : Word J} {i : Nat} (h : Split w i a b)
    {r : Word J} (f : Fine r) (p : ¬ has r i) : Split (.seq r w) i (.seq r a) b := by
  refine ⟨.seq f h.fine,fun k => Or.elim k p h.fresh,fun j k => Or.inr (h.tail j k),?_⟩
  intro s e x
  rw [emit,emit,h.atRun]

theorem first {w : Word J} (f : Fine w) (i : Nat) (h : has w i) :
    ∃ a b, Split w i a b := by
  induction f with
  | empty => cases h
  | letter j =>
    obtain rfl : i = j := h
    exact ⟨.empty,.empty,.empty,fun p => p,fun _ p => p.elim,fun _ _ _ => rfl⟩
  | @seq a b fa _ l r =>
    by_cases p : has a i
    · obtain ⟨_,_,k⟩ := l p
      exact ⟨_,_,k.append b⟩
    · obtain ⟨_,_,k⟩ := r (Or.resolve_left h p)
      exact ⟨_,_,k.prepend fa p⟩
  | @more a b j _ d l =>
    obtain ⟨_,_,k⟩ := l (Or.elim h id (d i))
    exact ⟨_,_,k.append (.gate j b)⟩

def fill (w : Word J) : Nat → Word J
  | 0 => w
  | j+1 => .letter j

theorem fill_fine {w : Word J} (p : Fine w) : ∀ i, Fine (fill w i)
  | 0 => p
  | _+1 => .letter _

theorem emit_fill (s : Bits J) (e : Ops) (w u : Word J) (x : Base) :
    emit s e (replaceLetters (fill u) w) x = emit s (insert (emit s e u) e) w x := by
  rw [emit_replace]
  exact same_emit _ _ _ _ _ (fun i _ => by cases i <;> rfl)

theorem emit_id (s : Bits J) (e : Ops) (w : Word J) (x : Base) :
    emit s e (replaceLetters (fill .empty) w) x = emit s (insert id e) w x :=
  emit_fill _ _ _ _ _

theorem ignore {w : Word J} (h : ¬ has w 0) (s : Bits J) (e : Ops)
    (f g : Base → Base) (x : Base) :
    emit s (insert f e) w x = emit s (insert g e) w x := by
  apply same_emit
  intro i p
  cases i with
  | zero => exact (h p).elim
  | succ => rfl

theorem reuse {w v : Word J} (p : inside v w) (u : Word J) :
    inside (replaceLetters (fill u) v) (.seq u (replaceLetters (fill .empty) w)) := by
  intro i t
  obtain ⟨j,k,m⟩ := (has_replace _ _ _).mp t
  cases j with
  | zero => exact Or.inl m
  | succ j => exact Or.inr ((has_replace _ _ _).mpr ⟨j+1,p _ k,m⟩)

/-! Recomputing p at the current endpoint can only add a suffix
of old letters. This is the reason for using p id in both switches. -/
theorem splice {w u : Word J} (p : Fine w) (q : Fine u) (j : J) :
    ∃ t : Word J, Fine t ∧ ∀ s e x,
      let a := use w s e
      let h := fun y => emit s e u (a id y)
      (if s j then a h x else a (fun _ => h x) x) = emit s e t x := by
  by_cases m : has w 0
  · obtain ⟨l,r,k⟩ := first p 0 m
    let z := replaceLetters (fill .empty) w
    let y := Word.seq u z
    have b : Fine y := .seq q (p.replace _ (fill_fine .empty))
    let v := replaceLetters (fill .empty) l
    let a := Word.seq v y
    let tail := replaceLetters (fill y) r
    have g : Fine a := .seq (k.fine.replace _ (fill_fine .empty)) b
    have f : inside tail a := fun i h => Or.inr (reuse k.tail y i h |>.elim id Or.inr)
    refine ⟨_,.more j g f,?_⟩
    intro s e x
    have er (x) : emit s e z x = use w s e id x := emit_id _ _ _ _
    have ey : emit s e y = fun x => emit s e u (use w s e id x) := by
      funext t
      rw [show y = Word.seq u z from rfl,emit,er]
    have vq (d : Base → Base) (t : Base) :
        emit s (insert d e) l t = emit s e v t :=
      (ignore k.fresh _ _ _ id _).trans (emit_id _ _ _ _).symm
    dsimp only
    rw [← ey]
    cases h : s j with
    | false =>
      simp only [Bool.false_eq_true,ite_false,emit,h]
      rw [← congrFun ey x]
      change emit s (insert (fun _ => emit s e y x) e) w x = emit s e a x
      rw [k.atRun,vq]
      rfl
    | true =>
      simp only [ite_true,emit,h]
      change emit s (insert (emit s e y) e) w x = emit s e a (emit s e tail x)
      rw [k.atRun,vq]
      unfold tail a
      rw [emit_fill s e r y x]
      rfl
  · refine ⟨_,p.replace _ (fill_fine .empty),?_⟩
    intro s e x
    rw [emit_id]
    dsimp only [use]
    split <;> exact ignore m _ _ _ _ _

end Matching.Adversary.Trace

/-! Every term with switched inputs produces a finite trace in the
word language. Letters can include arbitrary higher-order probes
once specialized to unary functions. -/
namespace Matching.Adversary.Trace

open Trim
open Switch (E)
open Powers (dark nil)
variable {J : Type} {Γ : Ctx}

def choose (j : J) (s : Bits J) : Tm [] A := if s j then E else N

def step (j : J) (p : Family J C) (f : Family J U) : Family J U :=
  fun s e t => eval dark nil (choose j s) (p s e t) (f s e t)

theorem step_eq (j : J) (p : Family J C) (f : Family J U) (s : Bits J) (e : Ops)
    (t : Tape) (x : Base) :
    step j p f s e t x =
      let h := fun y => f s e t (p s e t id y)
      if s j then p s e t h x else p s e t (fun _ => h x) x := by
  unfold step choose
  cases s j <;> rfl

theorem unchanged {p : Family J C} {f : Family J U}
    (hp : Good C p) (hf : Good U f) (j : J) (h : Erases p ∨ Silent f) :
    Good U (step j p f) := by
  have a : step j p f = fun s e t => eval dark nil E (p s e t) (f s e t) := by
    funext s e t x
    apply (step_eq j p f s e t x).trans
    dsimp only
    split
    · rfl
    · change p s e t _ x = p s e t (fun y => f s e t (p s e t id y)) x
      congr 2
      funext y
      rcases h with h|h
      · exact congrArg (f s e t) (h _ _ _ _ _)
      · exact h _ _ _ _ _
  rw [a]
  exact ((closed E).app hp).app hf

theorem switched {p : Family J C} {f : Family J U}
    (hp : Good C p) (hf : Good U f) (j : J) : Good U (step j p f) := by
  rcases church hp with k|⟨w,r,a⟩
  · exact unchanged hp hf _ (Or.inl k)
  rcases unary hf with k|⟨u,d,b⟩
  · exact unchanged hp hf _ (Or.inr k)
  obtain ⟨v,l,c⟩ := splice r d j
  have h : step j p f = fun s e _ => emit s e v := by
    funext s e t x
    apply (step_eq j p f s e t x).trans
    dsimp only
    have z : p s e t = use w s e := funext (a s e t)
    simp only [z,b]
    exact c s e x
  rw [h]
  exact shift l

theorem switch_good (j : J) : Good A (fun s _ _ => eval dark nil (choose j s)) :=
  fun _ _ _ a ρ τ _ b => switched (a.rename ρ τ) b j

def Supply (σ : Bits J → Sub Γ []) :=
  ∀ {a} (i : Var Γ a), Good a (fun s _ _ => eval dark nil (σ s i))

theorem word_form (σ : Bits J → Sub Γ []) (h : Supply σ) (v : Tm Γ C) :
    ∃ w, Fine w ∧ ∃ i, ∀ s e t, eval dark nil (sub (σ s) v) (e 0) (t 0) =
      emit s e w (endAt i t) := by
  have d := fundamental v (fun s _ _ {_} i => eval dark nil (σ s i)) h
  have g : Ground (fun s e t =>
      eval dark (fun i => eval dark nil (σ s i)) v (e 0) (t 0)) :=
    (d.app (letter 0)).app (endpoint 0)
  obtain ⟨w,i,k,a⟩ := g
  refine ⟨w,k,i,?_⟩
  intro s e t
  rw [eval_sub]
  exact a _ _ _

/-! Lengths of traces are sums of monomials in the activation bits.
Repeated factors in a monomial and repeated monomials are allowed. -/
open Powers (numeral observe recognize up)

def terms : Word J → List (List J)
  | .empty => []
  | .letter _ => [[]]
  | .seq l r => terms l ++ terms r
  | .gate j r => (terms r).map (j :: ·)

def hits (s : Bits J) (ps : List (List J)) := ps.countP (fun p => p.all s)

def off : Bits J := fun _ => false
def on : Bits J := fun _ => true

theorem hits_add (s : Bits J) (l r : List (List J)) :
    hits s (l ++ r) = hits s l + hits s r := by simp [hits]

theorem hits_gate (s : Bits J) (i : J) (ps : List (List J)) :
    hits s (ps.map (i :: ·)) = if s i then hits s ps else 0 := by
  cases h : s i <;> simp [hits,List.countP_map,Function.comp_def,h]

theorem hits_on (ps : List (List J)) : hits on ps = ps.length := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have h : a.all on = true := List.all_eq_true.mpr (fun _ _ => rfl)
    simp [hits,h] at ih ⊢
    omega

theorem tally (w : Word J) (s : Bits J) (x : Base) :
    emit s (fun _ => up) w x = Powers.offset (hits s (terms w)) x := by
  induction w generalizing x with
  | empty => exact (Powers.offset_zero x).symm
  | letter j =>
    change up x = Powers.offset 1 x
    cases x <;> simp [up,Powers.offset,Nat.add_comm]
  | seq _ _ h k =>
    rw [emit,terms,hits_add,h,k,Powers.offset_add]
  | gate j w h =>
    rw [emit,terms,hits_gate,h]
    cases s j <;> simp [Powers.offset_zero]

/-- One polynomial, with nonnegative integer coefficients, for every
assignment of arbitrarily many independent higher-order switches. -/
theorem polynomial (σ : Bits J → Sub Γ []) (h : Supply σ) (v : Tm Γ C) :
    (∀ s, observe (sub (σ s) v) = none) ∨
      ∃ ps : List (List J), ∀ s, Conv (sub (σ s) v) (numeral (hits s ps)) := by
  obtain ⟨w,_,i,k⟩ := word_form σ h v
  have f (s : Bits J) : observe (sub (σ s) v) =
      Powers.offset (hits s (terms w)) (endAt i (fun _ => some 0)) :=
    (k s (fun _ => up) (fun _ => some 0)).trans (tally _ _ _)
  cases i with
  | none => exact Or.inl f
  | some j =>
    right
    refine ⟨terms w,fun s => recognize.mp ?_⟩
    rw [f]
    exact congrArg some (Nat.add_zero _)

end Matching.Adversary.Trace

/-! With a single bank of switches, two endpoint tests characterize
conjunctions exactly. The full polynomial theorem applies even when
the result is unbounded. -/
namespace Matching.Adversary.Trace

open Trim
open Powers (numeral recognize)
variable {Γ : Ctx} {J : Type} {n : Nat}

theorem off_iff (p : List J) : p.all off = true ↔ p = [] := by
  cases p <;> simp [off]

theorem hit_pair (ps : List (List J)) (a : hits off ps = 1) (b : hits on ps = 2) :
    ∃ p : List J, p ≠ [] ∧ ∀ s, hits s ps = if p.all s then 2 else 1 := by
  rw [hits_on] at b
  rcases ps with _|⟨p,_|⟨q,_|⟨_,_⟩⟩⟩ <;> simp at b
  cases h : p.all off <;> cases k : q.all off <;> simp [hits,h,k] at a
  · obtain rfl := (off_iff _).mp k
    refine ⟨p,fun r => ?_,fun s => ?_⟩
    · subst p; cases h
    · cases e : p.all s <;> simp [hits,e]
  · obtain rfl := (off_iff _).mp h
    refine ⟨q,fun r => ?_,fun s => ?_⟩
    · subst q; cases k
    · cases e : q.all s <;> simp [hits,List.countP_cons,e]

theorem conjunctive (σ : Bits J → Sub Γ []) (h : Supply σ) (v : Tm Γ C)
    (a : Conv (sub (σ off) v) one) (b : Conv (sub (σ on) v) two) :
    ∃ p : List J, p ≠ [] ∧ ∀ s, Conv (sub (σ s) v) (scale (p.all s)) := by
  rcases polynomial σ h v with e|⟨ps,k⟩
  · cases ((e off).symm.trans ((recognize (n := 1)).mpr a))
  have l : hits off ps = 1 :=
    Option.some.inj ((recognize.mpr (k off)).symm.trans (recognize.mpr a))
  have u : hits on ps = 2 :=
    Option.some.inj ((recognize.mpr (k on)).symm.trans (recognize.mpr b))
  obtain ⟨p,d,f⟩ := hit_pair ps l u
  refine ⟨p,d,fun s => ?_⟩
  have w := k s
  rw [f] at w
  cases r : p.all s <;> rw [r] at w <;> exact w

def Bank : Nat → Ctx
  | 0 => []
  | n+1 => A :: Bank n

def assign : {n : Nat} → Bits (Fin n) → Sub (Bank n) []
  | 0, _ => empty
  | n+1, s => push (choose 0 s) (assign (n := n) (fun i => s i.succ))

theorem bank_safe {a : Ty} (i : Var (Bank n) a) :
    ∃ j : Fin n, a = A ∧ ∀ s, HEq (assign s i) (choose j s) := by
  induction n with
  | zero => cases i
  | succ n ih =>
    cases i with
    | vz => exact ⟨0,rfl,fun _ => HEq.rfl⟩
    | vs i =>
      obtain ⟨j,e,p⟩ := ih i
      exact ⟨j.succ,e,fun s => p (fun i => s i.succ)⟩

theorem bank_supply (n : Nat) : Supply (assign (n := n)) := by
  intro a i
  obtain ⟨j,rfl,p⟩ := bank_safe i
  have q : (fun s => assign s i) = fun s => choose j s :=
    funext fun s => eq_of_heq (p s)
  have e (s) : assign s i = choose j s := congrFun q s
  simp only [e]
  exact switch_good j

theorem single_bank (v : Tm (Bank n) C)
    (a : Conv (sub (assign off) v) one) (b : Conv (sub (assign on) v) two) :
    ∃ p : List (Fin n), p ≠ [] ∧ ∀ s, Conv (sub (assign s) v) (scale (p.all s)) :=
  conjunctive _ (bank_supply n) v a b

end Matching.Adversary.Trace

/-! Every nonempty conjunction is definable. Binary disjunction is
impossible even without a size or order bound on the body. -/
namespace Matching.Adversary.Trace

open Trim
variable {n : Nat}

def pin : {n : Nat} → Fin n → Var (Bank n) A
  | n+1,i => Fin.cases .vz (fun j => .vs (pin (n := n) j)) i

theorem supply_pin (s : Bits (Fin n)) (i : Fin n) : assign s (pin i) = choose i s := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun j => s j.succ) i

def conjunction : List (Fin n) → Tm (Bank n) C
  | [] => two
  | j :: js => .app (.var (pin j)) (conjunction js)

theorem computes (js : List (Fin n)) (s : Bits (Fin n)) :
    Conv (sub (assign s) (conjunction js)) (scale (js.all s)) := by
  induction js with
  | nil => exact .refl _
  | cons j js ih =>
    rw [conjunction,sub,sub,supply_pin,List.all_cons]
    apply (Conv.app (.refl _) ih).trans
    unfold choose
    cases s j <;> cases js.all s
    · exact Colours.inactive 0
    · exact Colours.inactive 1
    · exact Colours.active 1
    · exact Colours.active 2

def computesTable (t : Tm (Bank n) C) (f : Bits (Fin n) → Bool) :=
  ∀ s, Conv (sub (assign s) t) (scale (f s))

theorem classification (f : Bits (Fin n) → Bool) (l : f off = false) (h : f on = true) :
    (∃ t, computesTable t f) ↔ ∃ js : List (Fin n), js ≠ [] ∧ ∀ s, f s = js.all s := by
  constructor
  · rintro ⟨t,p⟩
    have a := p off
    have b := p on
    rw [l] at a
    rw [h] at b
    obtain ⟨js,q,g⟩ := single_bank t a b
    refine ⟨js,q,fun s => ?_⟩
    have e := ((p s).symm.trans (g s)).same_nf
    revert e
    cases f s <;> cases js.all s <;> intro e <;> first | rfl | cases e
  · rintro ⟨js,_,p⟩
    exact ⟨conjunction js,fun s => by rw [p]; exact computes js s⟩

theorem no_or : ¬ ∃ t, computesTable (n := 2) t (fun s => s 0 || s 1) := by
  rw [classification _ rfl rfl]
  rintro ⟨js,a,k⟩
  rcases js with _|⟨i,js⟩
  · exact a rfl
  · let s (j : Fin 2) := decide (j ≠ i)
    have b : (s 0 || s 1) = true := by
      have p : ∀ i : Fin 2, (decide ((0 : Fin 2) ≠ i) || decide ((1 : Fin 2) ≠ i)) = true :=
        by decide
      exact p _
    have d : s i = false := by simp [s]
    have t := k s
    rw [List.all_cons,d,b] at t
    cases t

end Matching.Adversary.Trace
