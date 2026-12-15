import AdvCode

/-! # Scoring a plan against all the root tests -/

/-! Each plan determines a wire at every row. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
variable {B : Board (Fin d)} {P : Palette (Fin d)}

def wire (B : Board (Fin d)) (P : Palette (Fin d)) : {n : Nat} → Plan n → Wires (Fin d) n
  | _, .stop i => stop B (literal i)
  | _, .step a i j w => step B P a (literal i) (literal j) (wire B P w)

theorem wire_hi (p : Plan n) : wire B P p (hi B) = id := by
  induction p with
  | stop => rfl
  | step _ _ _ _ h =>
    rw [wire,hi,step_canonical _ (Or.inl rfl)]
    exact h

theorem wire_lo (p : Plan n) : wire B P p (lo B) = id := by
  induction p with
  | stop => rfl
  | step _ _ _ _ h =>
    rw [wire,lo,step_canonical _ (Or.inr (Or.inl rfl))]
    exact h

theorem wire_kill (p : Plan n) : wire B P p (kill B) = off := by
  induction p with
  | stop => rfl
  | step _ _ _ _ h =>
    rw [wire,kill,step_canonical _ (Or.inr (Or.inr rfl))]
    exact h

theorem diag_literal (i : Name n) (x : Env (Fin d) n) :
    diag (literal i (mix x)) = id := funext fun _ => singleton_port .mix (x i) _

theorem wire_mix (p : Plan n) (x : Env (Fin d) n) : wire B P p (mix x) = id := by
  induction p with
  | stop i => exact diag_literal i x
  | step a i j w ih =>
    change diag (literal i (mix x)) ∘ diag (literal j (mix x)) ∘
      sequence (children (wire B P w) (mix x)) P.pairs = id
    rw [diag_literal,diag_literal]
    exact sequence_id (fun z => ih (bind x z)) _

/-! A literal plan satisfies every calibration. A game demands
the identity wire only when the plan wins at the prescribed profile. -/
theorem verify_ok {f x y} (p : x = one) (q : y = one) (h : f one = one) :
    verify f x y one = one := by
  subst x; subst y
  exact (mul_cold _ _).mpr ⟨rfl,h⟩

theorem wire_same (p : Plan n) (c : Fin d) : wire B P p (same c) one = one := by
  induction p with
  | stop => exact (mul_cold _ _).mpr ⟨rfl,same_port _⟩
  | step a i j w ih =>
    have h : wire B P w (more (same c) (c,c)) one = one := by
      unfold same
      rw [more_constant]
      exact ih
    exact verify_ok (same_port c) (same_port c) h

theorem wire_group (p : Plan n) (c : Fin d) (x : Env (Fin d) n) :
    wire B P p (group c x) one = one := by
  induction p with
  | stop i => exact (mul_cold _ _).mpr ⟨rfl,group_port c (x i)⟩
  | step a i j w ih =>
    exact verify_ok (group_port c (x i)) (group_port c (x j))
      (product_unit (v := children (wire B P w) (group c x)) (fun z => ih (bind x z)) P.pairs)

theorem wire_game (p : Plan n) (b : Bool) (x : Env (Fin d) n)
    (h : plays (B.game b) p x) : wire B P p (game b x) = id := by
  induction p with
  | stop i =>
    funext z
    apply (singleton_port (.game b) (x i)
      (fun j => pick ((B.game b).accept j) z)).trans
    change (B.game b).accept (x i) = true at h
    rw [h]
    rfl
  | step a i j w ih =>
    obtain ⟨f,e,k⟩ := h
    let v := children (wire B P w) (game b x)
    have l (z) : v (f z) = id := ih _ (k z)
    funext z
    let m (q) := fun t => entry v ((B.game b).next a q t) z
    apply (singleton_port (.game b) (x i)
      (fun q => port (.game b) (x j) (m q))).trans
    apply (singleton_port (.game b) (x j) (m (x i))).trans
    unfold m
    rw [e,entry,l,l]
    rfl

theorem play_pass (p : Plan n) {q : Demand (Fin d) n}
    (h : ∀ b x, q b x → plays (B.game b) p x) : Pass B q (wire B P p) := by
  constructor
  · intro r k
    cases k with
    | high => rw [wire_hi]; exact id_fix
    | low => rw [wire_lo]; exact id_fix
    | mix => rw [wire_mix]; exact id_fix
    | game b x e => rw [wire_game p b x (h b x e)]; exact id_fix
  · intro r k
    cases k with
    | same => exact wire_same _ _
    | group => exact wire_group _ _ _
  · rw [wire_kill]
    rfl

/-! Enumerate the finite root tests. There are two free choices of
colour in a mixed or grouped root row, one for each initial slot. -/
def start (B : Board D) (b : Bool) := begin B.ghost (B.game b).initial
def request (B : Board D) : Demand D 1 := fun b v => v = start B b

theorem winning_iff (B : Board D) : Winning B (request B) ↔ common B :=
  ⟨fun ⟨p,h⟩ => ⟨p,fun i => h i _ rfl⟩,
    fun ⟨p,h⟩ => ⟨p,fun i v e => (show v = start B i from e).symm ▸ h i⟩⟩

def profiles (P : Palette D) : List (Env D 1) := P.pairs.map (fun p => begin p.1 p.2)

theorem complete (P : Palette D) (v : Env D 1) : v ∈ profiles P := by
  refine List.mem_map.mpr ⟨(v none,v (some 0)),P.covers _,?_⟩
  funext j
  rcases j with _|i
  · rfl
  · have k : i = 0 := Subsingleton.elim _ _
    subst i
    rfl

def acceptRows (B : Board D) (P : Palette D) : List (Row D 1) :=
  hi B :: lo B :: game false (start B false) :: game true (start B true) ::
    (profiles P).map mix

def guardRows (P : Palette D) : List (Row D 1) :=
  P.all.flatMap (fun c => same c :: (profiles P).map (group c))

theorem acceptRows_iff (B : Board D) (P : Palette D) (r : Row D 1) :
    r ∈ acceptRows B P ↔ Hit B (request B) r := by
  constructor
  · intro h
    simp only [acceptRows,List.mem_cons,List.mem_map] at h
    rcases h with rfl|rfl|rfl|rfl|⟨u,_,rfl⟩
    · exact .high
    · exact .low
    · exact .game _ _ rfl
    · exact .game _ _ rfl
    · exact .mix u
  · intro h
    cases h with
    | high | low => simp [acceptRows]
    | mix u =>
      simp only [acceptRows,List.mem_cons,List.mem_map]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u,complete P _,rfl⟩)))
    | game b v e =>
      unfold request at e
      subst v
      cases b <;> simp [acceptRows]

theorem guardRows_iff (P : Palette D) (r : Row D 1) : r ∈ guardRows P ↔ Paths.Neg r := by
  simp only [guardRows,List.mem_flatMap,List.mem_map,List.mem_cons]
  constructor
  · rintro ⟨c,_,rfl|⟨v,_,rfl⟩⟩
    · exact .same c
    · exact .group c v
  · intro h
    cases h with
    | same c => exact ⟨c,P.full c,.inl rfl⟩
    | group c u => exact ⟨c,P.full c,.inr ⟨u,complete P u,rfl⟩⟩

end Matching.Adversary.Arena.Code

namespace Matching.Adversary.Arena

abbrev EndObs := Trim.C ⇒ Ans
def observeEnd : Powers.Model EndObs := fun c => c Powers.up (some 0)

end Matching.Adversary.Arena

/-! Collapse every row to one step on a three-valued counter.
    An accepted step must reflect the value two. Squaring prevents
    a hot constant from replacing the two supplied by the tail. -/
namespace Matching.Adversary.Arena.Code.Pack

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)}
  {v : Results d 1} {f : Wires (Fin d) 1}

inductive Kind where
  | close
  | guard
  | hit

abbrev Item (D : Type) := Kind × Row D 1

def script (B : Board D) (P : Palette D) : List (Item D) :=
  (.close,kill B) ::
    ((acceptRows B P).map (fun r => (.hit,r)) ++ (guardRows P).map (fun r => (.guard,r)))

def probe : Kind → Wire → Level
  | .close, w => w two
  | .guard, w | .hit, w => w one

def tail : Kind → Wire → Level → Level
  | .hit, w => w
  | .guard, _ | .close, _ => id

def step (k : Kind) (w : Wire) (x : Level) :=
  let a := probe k w
  (a.mul a).mul (tail k w x)

def required : Kind → Wire → Prop
  | .close, w => w two = one
  | .guard, w => w one = one
  | .hit, w => Fix w

theorem square_two (x y : Level) :
    (x.mul x).mul y = two ↔ x = one ∧ y = two := by
  cases x <;> cases y <;> decide

theorem detect {w : Wire} (s : Shape w) (k : Kind) (x : Level) :
    step k w x = two ↔ required k w ∧ x = two := by
  unfold step
  rw [square_two]
  cases k with
  | close | guard => rfl
  | hit =>
    change w one = one ∧ w x = two ↔ Fix w ∧ x = two
    constructor
    · rintro ⟨a,b⟩
      cases s with
      | blank => cases b
      | direct => exact ⟨id_fix,b⟩
      | raised => cases x <;> cases b
      | hot h => exact (h _ a).elim
    · rintro ⟨a,rfl⟩
      exact a

def score (f : Wires D 1) (l : List (Item D)) :=
  l.foldr (fun i x => step i.1 (f i.2) x) two

theorem score_iff {f : Wires D 1} (s : ∀ r, Shape (f r)) (l : List (Item D)) :
    score f l = two ↔ ∀ i ∈ l, required i.1 (f i.2) := by
  induction l with
  | nil => simp [score]
  | cons i l ih =>
    change step i.1 (f i.2) (score f l) = two ↔ _
    rw [detect (s _),ih,List.forall_mem_cons]

theorem passes (s : ∀ r, Shape (f r)) :
    score f (script B P) = two ↔ Pass B (request B) f := by
  rw [score_iff s]
  simp only [script,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map,
    required,acceptRows_iff,guardRows_iff]
  exact ⟨fun ⟨k,h,g⟩ => ⟨fun {_} => h _,fun {_} => g _,k⟩,
    fun a => ⟨a.close,fun _ h => a.yes h,fun _ g => a.no g⟩⟩

/-! On positive answers, the numerical fold returns two exactly
when the three-valued fold returns two. -/
def mark : Kind → Model A → Model C
  | .close, h => h (count 2)
  | .guard, h | .hit, h => h (count 1)

def next : Kind → Model A → Model C → Model C
  | .hit, h => h
  | .close, _ | .guard, _ => id

def applyStep (k : Kind) (h : Model A) (x : Model C) : Model C :=
  let a := mark k h
  pass a (mult (mult a a) (next k h x))

def total (v : Results d 1) (l : List (Item (Fin d))) :=
  l.foldr (fun i x => applyStep i.1 (v i.2) x) (count 2)

theorem measured {w : Wire} {h : Model A} (a : Acts w h) (k : Kind) {x t}
    (b : Means x t) : Means (step k w x) (applyStep k h t) := by
  have l : Means (probe k w) (mark k h) := by
    cases k
    · exact a.map Means.double
    · exact a.map Means.unit
    · exact a.map Means.unit
  have r : Means (tail k w x) (next k h t) := by
    cases k
    · exact b
    · exact b
    · exact a.map b
  have j := (l.mul l).mul r
  obtain ⟨i,p,_⟩ := l
  unfold applyStep
  dsimp only
  rw [p,pass_pos]
  rw [p] at j
  exact j

theorem exact_total (p : ∀ r, Acts (f r) (v r)) (l : List (Item (Fin d))) :
    Means (score f l) (total v l) := by
  induction l with
  | nil => exact Means.double
  | cons i _ ih => exact measured (p _) i.1 ih

theorem reads_two {x t} (p : Means x t) :
    observeEnd t = some 2 ↔ x = two := by
  constructor
  · obtain ⟨i,rfl,rfl⟩ := p
    unfold observeEnd
    rw [read_count]
    intro e
    exact congrArg Level.of (Option.some.inj e : i.val = 2)
  · rintro rfl
    rw [p.small (by decide)]
    exact read_count 2

def markTm (k : Kind) (h : Tm Γ A) : Tm Γ C :=
  .app h (numeral (match k with | .close => 2 | _ => 1))

def nextTm (k : Kind) (h : Tm Γ A) (x : Tm Γ C) : Tm Γ C :=
  match k with
  | .hit => .app h x
  | _ => x

def stepTm (k : Kind) (h : Tm Γ A) (x : Tm Γ C) : Tm Γ C :=
  let y := markTm k h
  passTm y (Powers.join (Powers.join y y) (nextTm k h x))

theorem eval_step (k : Kind) (e : Assignment Counts Γ) (h : Tm Γ A) (x : Tm Γ C) :
    eval dark e (stepTm k h x) = applyStep k (eval dark e h) (eval dark e x) := by
  have a : eval dark e (markTm k h) = mark k (eval dark e h) := by
    cases k <;> exact congrArg (eval dark e h) (eval_n e _)
  have b : eval dark e (nextTm k h x) = next k (eval dark e h) (eval dark e x) := by
    cases k <;> rfl
  unfold stepTm
  rw [eval_pass]
  change pass (eval dark e (markTm k h)) (mult (mult (eval dark e (markTm k h))
    (eval dark e (markTm k h))) (eval dark e (nextTm k h x))) = _
  rw [a,b]
  rfl

/-! The order-eight proof and the one-call observer use this same target. -/
abbrev Result := U ⇒ o ⇒ (o ⇒ Ans) ⇒ Ans

def answer2 : Tm [] Result :=
  .lam (.lam (.lam (.app (.var .vz)
    (.app (.var (.vs (.vs .vz))) (.app (.var (.vs (.vs .vz))) (.var (.vs .vz)))))))

end Matching.Adversary.Arena.Code.Pack
