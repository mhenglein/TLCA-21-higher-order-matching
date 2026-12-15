import AdvFactorMask
import Tables

/-! # A low-order code cannot hide a change of sensitivity

Use the two bound variables of a selector to supply true and false.
At order two a uniform response to a flag is always a projection
or a constant. Thus every argument used in the order-three test
can be supplied by the candidate itself. -/

namespace Matching.Adversary.Selector

open Factor
open Trim (o C)
open Powers (Tape dark nil)
open Fragment (Binders)
variable {Γ : Ctx} {a : Ty} {r : Test} {I : Type}

abbrev Choice := o ⇒ o ⇒ o
abbrev Basic (t : Tm Γ a) := Binders (· = o) t

/-- A uniform response uses the same variable across all assignments. -/
theorem present (k : a.order ≤ 2) (p : Arena.Pure a)
    (i₀ : I) (e : I → Assignment Bits Γ)
    (constants : ∀ b : Bool, ∃ v : Var Γ o, ∀ i, e i v = b)
    (m : I → Paint) (marks : ∀ j, ∃ v : Var Γ o, ∀ i, e i v = m i j)
    {s : Values a} (f : I → Bit a) (h : ∀ i, Uniform r (m i) a s (f i)) :
    ∃ t : Tm Γ a, Basic t ∧ ∀ i, eval white (e i) t = f i := by
  induction a generalizing Γ I with
  | atom n =>
    obtain rfl : n = 0 := p
    rcases (h i₀).here with ⟨u,_⟩ | ⟨j,c,u,_⟩
    · obtain ⟨v,hv⟩ := constants true
      refine ⟨.var v,trivial,fun i => (hv i).trans ?_⟩
      rcases (h i).here with ⟨_,w⟩ | ⟨_,_,w,_⟩
      · exact w.symm
      · exact (w.live u).elim
    · have pick : ∃ v : Var Γ o, ∀ i, e i v = (m i j || flag r c) := by
        cases flag r c with
        | false => simp only [Bool.or_false]; exact marks j
        | true => simp only [Bool.or_true]; exact constants true
      obtain ⟨v,hv⟩ := pick
      exact ⟨.var v,trivial,fun i => (hv i).trans (u.read (h i).here).symm⟩
  | arr a b _ ih =>
    obtain ⟨⟨j,rfl⟩,kb⟩ := first_order k
    obtain rfl : j = 0 := p.1
    let E (i : I × Bool) : Assignment Bits (o :: Γ) := extend (D := Bits) (a := o) i.2 (e i.1)
    let M (i : I × Bool) := more i.2 (m i.1)
    have K : ∀ b : Bool, ∃ v : Var (o :: Γ) o, ∀ i, E i v = b := by
      intro z
      obtain ⟨v,hv⟩ := constants z
      exact ⟨.vs v,fun i => hv i.1⟩
    have L : ∀ j, ∃ v : Var (o :: Γ) o, ∀ i, E i v = M i j := by
      intro j
      cases j with
      | zero => exact ⟨.vz,fun _ => rfl⟩
      | succ j =>
        obtain ⟨v,hv⟩ := marks j
        exact ⟨.vs v,fun i => hv i.1⟩
    obtain ⟨t,ht,w⟩ := ih kb p.2 (i₀,false) E K M L (fun i => f i.1 i.2)
      (fun i => at_fresh (h i.1) i.2)
    exact ⟨.lam t,⟨rfl,ht⟩,fun i => funext fun x => w (i,x)⟩


def bits (σ : Sub Γ []) : Assignment Bits Γ := fun i => eval white blank (σ i)

def answer (p : Tm Γ Choice) (σ : Sub Γ []) : Bool := eval white (bits σ) p true false

def SameChoice (σ τ : Sub Γ []) :=
  ∀ p : Tm Γ Choice, Basic p → answer p σ = answer p τ

def inputs (σ : Sub Γ []) : Assignment Bits (o :: o :: Γ) :=
  extend (D := Bits) (a := o) false (extend (D := Bits) (a := o) true (bits σ))

theorem project {m : Paint} {s : Values a} {f : Bit a}
    (h : Uniform r m a s f) (k : a.order ≤ 2) (p : Arena.Pure a) :
    ∃ t : Tm (o :: o :: Γ) a, Basic t ∧ ∀ σ : Sub Γ [], eval white (inputs σ) t = f := by
  have K : ∀ b : Bool, ∃ v : Var (o :: o :: Γ) o, ∀ σ : Sub Γ [], inputs σ v = b := by
    intro b
    cases b with
    | false => exact ⟨.vz,fun _ => rfl⟩
    | true => exact ⟨.vs .vz,fun _ => rfl⟩
  exact present k p (fun _ => Tm.con 0 : Sub Γ []) inputs K
    (fun _ => m) (fun j => K (m j)) (fun _ => f) (fun _ => h)

variable {σ τ : Sub Γ []}

/-- Keep a single syntactic probe for each test and tape marking.
Every argument fed to it can itself be presented in the two-variable context. -/
theorem reflect (same : SameChoice σ τ) (d : a.order ≤ 3) (p : Arena.Pure a)
    {s t : Values a}
    (h : ∀ (ρ : Nat → Nat) (r : Test) (m : Paint), ∃ q : Tm (o :: o :: Γ) a,
      Basic q ∧ Shows r m a (fun z e => s z (e ∘ ρ)) (eval white (inputs σ) q) ∧
      Shows r m a (fun z e => t z (e ∘ ρ)) (eval white (inputs τ) q)) :
    Linked a s t := by
  induction a with
  | atom j =>
    obtain rfl : j = 0 := p
    apply sync_iff.mpr
    intro r m
    obtain ⟨q,f,u,v⟩ := h id r m
    have e : eval white (inputs σ) q = eval white (inputs τ) q :=
      same (.lam (.lam q)) ⟨rfl,rfl,f⟩
    rw [e] at u
    exact ⟨_,u,v⟩
  | arr a b _ ih =>
    obtain ⟨d₁,d₂⟩ := Nat.max_le.mp d
    intro ρ x y l
    refine ih d₂ p.2 ?_
    intro π r m
    obtain ⟨q,f,u,v⟩ := h (π ∘ ρ) r m
    have k := Nat.le_of_succ_le_succ d₁
    obtain ⟨z,sx,sy⟩ := low (l.reindex π) k r m
    obtain ⟨arg,ha,w⟩ := project (Γ := Γ) sx k p.1
    refine ⟨.app q arg,⟨f,ha⟩,?_,?_⟩
    · rw [eval,w]
      exact u _ _ sx.here
    · rw [eval,w]
      exact v _ _ sy.here

def Small (Γ : Ctx) := ∀ {a}, Var Γ a → a.order ≤ 3 ∧ Arena.Pure a

theorem bounded {t : Tm Γ a} (d : Small Γ) (h : Basic t) :
    Fragment.All (fun b => b.order ≤ 3 ∧ Arena.Pure b) t := by
  apply Fragment.inspect h d
  · rintro b rfl
    exact ⟨by decide,rfl⟩
  · exact fun {_ _} v => ⟨(Nat.max_le.mp v.1).2,v.2.2⟩
  · rintro b c rfl v
    exact ⟨Nat.max_le.mpr ⟨by decide,v.1⟩,rfl,v.2⟩

/-- Agreement of the candidate's binary choices implies agreement
of sensitivity, even for a decoder with unrestricted internal types. -/
theorem invariant (d : Small Γ) (same : SameChoice σ τ) (t : Tm (C :: Γ) C) :
    trials σ t false = trials σ t true ↔ trials τ t false = trials τ t true := by
  have v : ∀ {b} (i : Var (C :: Γ) b), Linked b
      (fun x _ => useAt σ x i) (fun x _ => useAt τ x i) := by
    intro b i
    cases i with
    | vz =>
      have n (σ : Sub Γ []) : (fun x (_ : Tape) => useAt σ x .vz) =
          (fun x _ => Powers.count (sample x)) := by
        funext x e f z
        exact Powers.eval_numeral dark nil _ _ _
      rw [n,n]
      exact parameter
    | vs i =>
      apply reflect same (d i).1 (d i).2
      intro ρ r m
      exact ⟨.var (.vs (.vs i)),trivial,
        shows_term (σ i) (fun _ _ => nil) blank (fun j => nomatch j),
        shows_term (τ i) (fun _ _ => nil) blank (fun j => nomatch j)⟩
  have k := linked_term t (fun x _ => useAt σ x) (fun x _ => useAt τ x) v
  simp only [trials_eq]
  exact change_test (k id _ _ probe id _ _ (coordinate 0 0))


/-! A closed selector without constants really selects its left or
right argument. Its Boolean result also specifies its action in every
other interpretation. This step has no order restriction. -/

def PureCode (σ : Sub Γ []) := ∀ {b} (i : Var Γ b), symbols (σ i) = []

variable {D : Nat → Type}

def picks (x y : D 0) : (a : Ty) → Bit a → Val D a → Prop
  | .atom 0, b, z => z = cond b x y
  | .atom (_+1), _, _ => True
  | .arr a b, f, g => ∀ u v, picks x y a u v → picks x y b (f u) (g v)

theorem transfer (x y : D 0) (k : Constants D) {t : Tm Γ a} (ht : symbols t = [])
    (e : Assignment Bits Γ) (g : Assignment D Γ)
    (h : ∀ {b} (i : Var Γ b), picks x y b (e i) (g i)) :
    picks x y a (eval white e t) (eval k g t) := by
  induction t with
  | var i => exact h i
  | con => cases ht
  | app _ _ l u =>
    obtain ⟨h₁,h₂⟩ := List.append_eq_nil_iff.mp ht
    exact l h₁ e g h _ _ (u h₂ e g h)
  | lam _ ih =>
    intro u v l
    apply ih ht (extend u e) (extend v g)
    intro _ i
    cases i with
    | vz => exact l
    | vs i => exact h i

theorem choose {p : Tm Γ Choice} (hp : Basic p) (hs : PureCode σ)
    (k : Constants D) (e : Assignment D []) (x y : D 0) :
    eval k (fun i => eval k e (σ i)) p x y = if answer p σ then x else y := by
  have h := transfer x y k (Fragment.no_symbol hp) (bits σ) (fun i => eval k e (σ i))
    (fun i => transfer x y k (hs i) blank e (fun j => nomatch j))
  have e' : eval k (fun i => eval k e (σ i)) p x y = cond (answer p σ) x y :=
    h true x rfl false y rfl
  rw [e']
  cases answer p σ <;> rfl

def literal (b : Bool) : Tm Γ Choice :=
  .lam (.lam (if b then .var (.vs .vz) else .var .vz))

theorem selects {p : Tm Γ Choice} (hp : Basic p) (hs : PureCode σ) :
    Conv (sub σ p) (literal (answer p σ)) := by
  apply by_eval
  intro e
  rw [eval_sub]
  funext x y
  refine (choose hp hs rigid e x y).trans ?_
  cases answer p σ <;> rfl

def branch (p u v : Tm Γ Choice) : Tm Γ Choice :=
  let up := fun t : Tm Γ Choice => ren (Δ := o :: o :: Γ) (fun i => .vs (.vs i)) t
  let read := fun t => Tm.app (.app (up t) (.var (.vs .vz))) (.var .vz)
  .lam (.lam (.app (.app (up p) (read u)) (read v)))

theorem branch_basic {p u v : Tm Γ Choice} (hp : Basic p) (hu : Basic u) (hv : Basic v) :
    Basic (branch p u v) :=
  ⟨rfl,rfl,⟨Fragment.rename hp _,⟨Fragment.rename hu _,trivial⟩,trivial⟩,
    ⟨Fragment.rename hv _,trivial⟩,trivial⟩

theorem answer_branch {p u v : Tm Γ Choice} (hp : Basic p) (hs : PureCode σ) :
    answer (branch p u v) σ = if answer p σ then answer u σ else answer v σ := by
  simp only [answer,branch,eval,eval_ren,extend]
  exact choose hp hs white blank _ _


/-! There are finitely many Boolean observations of a fixed context.
We enumerate a superset. A split may use only a syntactic selector,
never an arbitrary function in that superset. -/

def ground : Table Bool := Table.ofList [false,true] (by intro b; cases b <;> simp)

def values : (a : Ty) → Table (Bit a)
  | .atom _ => ground
  | .arr a b => (values a).fn (values b) (top b)

def assignments : (Γ : Ctx) → Table (Assignment Bits Γ)
  | [] => ground.image (fun _ => @blank) (fun _ => false) (by intro e; funext _ i; cases i)
  | a :: Γ =>
    ((values a).product (assignments Γ)).image
      (fun p => extend p.1 p.2) (fun e => (e .vz,fun i => e (.vs i)))
      (by intro e; funext _ x; cases x <;> rfl)

abbrev Observation (Γ : Ctx) := Assignment Bits Γ → Bool

def test (p : Tm Γ Choice) : Observation Γ := fun e => eval white e p true false

theorem decide_on (u : I → Sub Γ []) (goal : I → Bool) (l : List (Observation Γ))
    (ok : I → Prop) (h : ∀ i, ok i → PureCode (u i))
    (det : ∀ i j, ok i → ok j →
      (∀ p : Tm Γ Choice, Basic p → test p ∈ l → answer p (u i) = answer p (u j)) →
      goal i = goal j) :
    ∃ p : Tm Γ Choice, Basic p ∧ ∀ i, ok i → answer p (u i) = goal i := by
  induction l generalizing ok with
  | nil =>
    by_cases n : ∃ i, ok i
    · obtain ⟨i,hi⟩ := n
      have v : Basic (literal (Γ := Γ) (goal i)) ∧
          ∀ σ : Sub Γ [], answer (literal (goal i)) σ = goal i := by
        cases goal i <;> exact ⟨⟨rfl,rfl,trivial⟩,fun _ => rfl⟩
      refine ⟨_,v.1,fun j hj => (v.2 _).trans (det i j hi hj ?_)⟩
      simp
    · exact ⟨literal false,⟨rfl,rfl,trivial⟩,fun i hi => (n ⟨i,hi⟩).elim⟩
  | cons f l ih =>
    by_cases n : ∃ p : Tm Γ Choice, Basic p ∧ test p = f
    · obtain ⟨p,hp,rfl⟩ := n
      have side (b : Bool) := ih (fun i => ok i ∧ answer p (u i) = b)
        (fun i hi => h i hi.1) (by
          intro i j hi hj w
          apply det i j hi.1 hj.1
          intro q hq hmem
          rcases List.mem_cons.mp hmem with e | e
          · exact (congrFun e (@bits Γ (u i))).trans
              ((hi.2.trans hj.2.symm).trans (congrFun e (@bits Γ (u j))).symm)
          · exact w q hq e)
      obtain ⟨s,hs,ws⟩ := side true
      obtain ⟨t,ht,wt⟩ := side false
      refine ⟨branch p s t,branch_basic hp hs ht,?_⟩
      intro i hi
      rw [answer_branch hp (h i hi)]
      cases e : answer p (u i) with
      | true => exact ws i ⟨hi,e⟩
      | false => exact wt i ⟨hi,e⟩
    · apply ih ok h
      intro i j hi hj w
      apply det i j hi hj
      exact fun p hp e => w p hp ((List.mem_cons.mp e).resolve_left (fun he => n ⟨p,hp,he⟩))

/-- The index type need not be finite. -/
theorem classify (u : I → Sub Γ []) (goal : I → Bool) (h : ∀ i, PureCode (u i))
    (det : ∀ i j, SameChoice (u i) (u j) → goal i = goal j) :
    ∃ p : Tm Γ Choice, Basic p ∧ ∀ i, answer p (u i) = goal i := by
  let T := (assignments Γ).fn ground false
  obtain ⟨p,hp,w⟩ := decide_on u goal T.rows (fun _ => True) (fun i _ => h i)
    (fun i j _ _ e => det i j (fun q hq => e q hq (T.covers _)))
  exact ⟨p,hp,fun i => w i trivial⟩


/-- Lift a ground selector to a choice between Church numerals. -/
def pickC (p : Tm Γ Choice) (s t : Tm Γ C) : Tm Γ C :=
  let weaken : Ren Γ (o :: Trim.U :: Γ) := fun i => .vs (.vs i)
  let use := fun x : Tm Γ C => Tm.app (.app (ren weaken x) (.var (.vs .vz))) (.var .vz)
  .lam (.lam (.app (.app (ren weaken p) (use s)) (use t)))

theorem eval_pick (p : Tm Γ Choice) (s t : Tm Γ C) (k : Constants D) (e : Assignment D Γ)
    (f : D 0 → D 0) (x : D 0) :
    eval k e (pickC p s t) f x = eval k e p (eval k e s f x) (eval k e t f x) := by
  simp only [pickC,eval]
  erw [eval_ren,eval_ren,eval_ren]
  rfl

def decoder (p : Tm Γ Choice) : Tm (C :: Γ) C :=
  pickC (ren shift p) (.var .vz) (Powers.numeral 1)

theorem decode {p : Tm Γ Choice} (hp : Basic p) (hs : PureCode σ) (x : Bool) :
    trials σ (decoder p) x = some (if answer p σ then sample x else 1) := by
  rw [trials_eq,decoder]
  erw [eval_pick,eval_ren]
  refine (choose hp hs dark nil _ _).trans ?_
  cases x <;> cases answer p σ <;> rfl

def Changes (σ : Sub Γ []) (t : Tm (C :: Γ) C) := trials σ t false ≠ trials σ t true

/-- For arbitrary families of pure codes of order at most three, a
bit can be observed by a change between the two numerical trials iff
a selector using only ground binders exposes it to the candidate. -/
theorem sensitivity_iff (d : Small Γ) (u : I → Sub Γ []) (h : ∀ i, PureCode (u i))
    (goal : I → Bool) :
    (∃ t : Tm (C :: Γ) C, ∀ i, Changes (u i) t ↔ goal i = true) ↔
    ∃ p : Tm Γ Choice, Basic p ∧ ∀ i, Conv (sub (u i) p) (literal (goal i)) := by
  constructor
  · rintro ⟨t,w⟩
    obtain ⟨p,hp,hw⟩ := classify u goal h (by
      intro i j e
      exact Bool.eq_iff_iff.mpr ((w i).symm.trans
        ((not_congr (invariant d e t)).trans (w j))))
    refine ⟨p,hp,fun i => ?_⟩
    rw [← hw i]
    exact selects hp (h i)
  · rintro ⟨p,hp,w⟩
    refine ⟨decoder p,fun i => ?_⟩
    have e := (w i).semantic white blank
    rw [eval_sub] at e
    have b : answer p (u i) = goal i := by
      refine (congrFun (congrFun e true) false).trans ?_
      cases goal i <;> rfl
    rw [Changes,decode hp (h i),decode hp (h i),b]
    cases goal i <;> decide


/-! The bound is sharp already for a one-slot register. Here the
candidate may even use arbitrary constants and binders. -/

def Hidden (r : Nat) : Prop :=
  ∃ (Γ : Ctx) (u : Bool → Sub Γ []) (t : Tm (C :: Γ) C),
    (∀ {a}, Var Γ a → a.order ≤ r ∧ Arena.Pure a) ∧
    (∀ b, PureCode (u b)) ∧ (∀ b, Changes (u b) t ↔ b = true) ∧
    ¬ ∃ p : Tm Γ Choice, ∀ b, Conv (sub (u b) p) (literal b)

open Arena.Code (tokenTm pure_box)
open Arena (Mode)

def state (b : Bool) : Mode (Fin 1) := if b then .high else .low

def guarded (b : Bool) : Sub [Probe.Box 1] [] := push (tokenTm (state b) 0) empty

theorem no_readout : ¬ ∃ p : Tm [Probe.Box 1] Choice,
    ∀ b, Conv (sub (guarded b) p) (literal b) := by
  rintro ⟨p,h⟩
  have k (b c : Bool) : Factor.Rel (bits (guarded b)) (bits (guarded c)) := by
    intro a i
    cases i with
    | vz => exact token_below (state b) (state c) 0 0
    | vs i => cases i
  have l := below_term p _ _ (k true true) (k false false) (k true false)
  have e (b : Bool) : eval white (bits (guarded b)) p = eval white blank (literal b) := by
    rw [← (h b).semantic white blank,eval_sub]
    rfl
  rw [e,e] at l
  exact Bool.noConfusion (l true true id id id false false id id id rfl)

theorem hidden_iff (r : Nat) : Hidden r ↔ 4 ≤ r := by
  constructor
  · rintro ⟨Γ,u,t,k,h,v,w⟩
    apply Nat.le_of_not_lt
    intro e
    have d : Small Γ := fun i => ⟨Nat.le_trans (k i).1 (Nat.le_of_lt_succ e),(k i).2⟩
    obtain ⟨p,_,hp⟩ := (sensitivity_iff d u h id).mp ⟨t,v⟩
    exact w ⟨p,hp⟩
  · intro e
    refine ⟨[Probe.Box 1],guarded,testBox 0,?_,?_,?_,no_readout⟩
    · intro a i
      cases i with
      | vz => exact ⟨e,pure_box 1⟩
      | vs i => cases i
    · intro b a i
      cases i with
      | vz => cases b <;> rfl
      | vs i => cases i
    · intro b
      exact (not_congr (switches (state b) 0 0)).trans (by cases b <;> decide)

end Matching.Adversary.Selector
