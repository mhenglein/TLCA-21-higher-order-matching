import AdvTraceWord
import AdvColourChoice

/-! # Classifying the Boolean tables of the switches -/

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

end Matching.Adversary.Trace

/-! Lengths of traces are sums of monomials in the activation bits.
Repeated factors in a monomial and repeated monomials are allowed. -/
namespace Matching.Adversary.Trace

open Trim
open Powers (numeral observe recognize up)

variable {J : Type} {Γ : Ctx}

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
