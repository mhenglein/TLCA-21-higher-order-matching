import AdvSelector
import AdvDirectWitness
import Interpolation

/-! # A low-order register lets a candidate skip both games

Keep the direct scoring script exactly as it is. Arbitrary closed
argument lists replace the specific inputs of each call. No assumption
on the transition or on the order of these extra arguments is needed. -/

namespace Matching.Adversary.Bypass

open Arena Arena.Paths Arena.Code Probe
open Direct (TestRow shareStep eval_share)
open Trim (o C A)
open Powers (Model dark nil count numeral)
open Interpolation (domains feed close)
open Selector (Basic PureCode SameChoice Changes)

variable {Γ Δ : Ctx} {d : Nat} {B : Board (Fin d)} {P : Palette (Fin d)}

abbrev Root (d : Nat) := TestRow d 1
abbrev Supply (d : Nat) (Δ : Ctx) := Root d → Sub Δ []
abbrev Goal (Δ : Ctx) := domains Δ A

def invoke (s : Sub Δ []) : Tm [Goal Δ] A :=
  feed (fun i => ren shift (s i)) (.var .vz)

def body (s : Supply d Δ) (l : List (Pack.Item (Fin d))) : Tm [Goal Δ] C :=
  l.foldr (fun i x => Tm.app (.app (shareStep i.1) (invoke (s i.2))) x) (numeral 2)

def equation (B : Board (Fin d)) (P : Palette (Fin d)) (s : Supply d Δ) : Problem :=
  ⟨[Goal Δ],C,body s (Pack.script B P),numeral 2⟩

def result (s : Supply d Δ) (t : Tm Δ A) (r : Root d) := eval dark nil (sub (s r) t)

theorem applied (s : Sub Δ []) (t : Tm Δ A) :
    Conv (sub (push (close t) empty) (invoke s)) (sub s t) := by
  rw [invoke,Interpolation.feed_sub]
  have eq {a : Ty} (x : Tm [] a) : sub (push (close t) empty) (ren shift x) = x := by
    rw [sub_ren,empty_unique (fun i => push (close t) empty (shift i)) vars,sub_id]
  simp only [eq]
  exact Interpolation.feed_close t s

theorem share_sub (k : Pack.Kind) (σ : Sub Γ Δ) :
    sub σ (shareStep k) = shareStep k := by cases k <;> rfl

theorem score (s : Supply d Δ) (t : Tm Δ A) (l : List (Pack.Item (Fin d))) :
    eval dark nil (sub (push (close t) empty) (body s l)) = Pack.total (result s t) l := by
  induction l with
  | nil => exact eval_n nil 2
  | cons i l ih =>
    let σ : Sub [Goal Δ] [] := push (close t) empty
    change eval dark nil (sub σ (.app (.app (shareStep i.1)
      (invoke (s i.2))) (body s l))) = _
    dsimp only [σ]
    rw [sub,sub,share_sub,eval_share,ih,(applied _ _).semantic dark nil]
    rfl

/-- The stop plan needs to pass only the non-game tests. -/
structure Ready (B : Board (Fin d)) (q : Demand (Fin d) 1) (v : Results d 1) : Prop where
  hit : ∀ {r}, Hit B q r → v r (count 1) = count 1 ∧ v r (count 2) = count 2
  guard : ∀ {r}, Paths.Neg r → v r (count 1) = count 1
  finish : v (kill B) (count 2) = count 1

def rest (_ : Bool) (_ : Env (Fin d) 1) := False

theorem ready_of_pass {q : Demand (Fin d) 1} {v : Results d 1} {f : Wires (Fin d) 1}
    (a : ∀ r, Acts (f r) (v r)) (p : Pass B q f) : Ready B q v := by
  constructor
  · intro r h
    obtain ⟨u,w⟩ := p.yes h
    have e := (a r).map Means.unit
    have g := (a r).map Means.double
    rw [u] at e
    rw [w] at g
    exact ⟨e.small (by decide),g.small (by decide)⟩
  · intro r h
    have e := (a r).map Means.unit
    rw [p.no h] at e
    exact e.small (by decide)
  · have e := (a (kill B)).map Means.double
    rw [p.close] at e
    exact e.small (by decide)

/-- Every literal plan, including immediate stop on the spare slot,
meets the calibration premise of the test below. -/
theorem plan_ready (B : Board (Fin d)) (P : Palette (Fin d)) (w : Plan 1) :
    Ready B rest (Direct.run B P (eval dark nil (Direct.witness d w))) :=
  ready_of_pass (Direct.witness_acts B P w) (Direct.actual_pass w (fun _ _ e => False.elim e))

variable {v : Results d 1}

theorem ready_step (p : Ready B (request B) v)
    (i : Pack.Item (Fin d)) (h : i ∈ Pack.script B P) :
    Pack.applyStep i.1 (v i.2) (count 2) = count 2 := by
  simp only [Pack.script,List.mem_cons,List.mem_append,List.mem_map] at h
  rcases h with rfl | ⟨r,h,rfl⟩ | ⟨r,h,rfl⟩
  · change pass (v (kill B) (count 2))
      (mult (mult (v (kill B) (count 2)) (v (kill B) (count 2))) (count 2)) = _
    rw [p.finish]
    rfl
  · obtain ⟨a,b⟩ := p.hit ((acceptRows_iff _ _ _).mp h)
    change pass (v r (count 1)) (mult (mult (v r (count 1)) (v r (count 1))) (v r (count 2))) = _
    rw [a,b]
    rfl
  · have a := p.guard ((guardRows_iff _ _).mp h)
    change pass (v r (count 1)) (mult (mult (v r (count 1)) (v r (count 1))) (count 2)) = _
    rw [a]
    rfl

theorem ready_score (p : Ready B (request B) v) (P : Palette (Fin d)) :
    Pack.total v (Pack.script B P) = count 2 := by
  suffices ∀ l, (∀ i ∈ l, i ∈ Pack.script B P) → Pack.total v l = count 2 from
    this _ (fun _ h => h)
  intro l h
  induction l with
  | nil => rfl
  | cons i l ih =>
    change Pack.applyStep i.1 (v i.2) (Pack.total v l) = _
    rw [ih (fun j hj => h j (.tail _ hj))]
    exact ready_step p i (h _ (.head _))

abbrev play (B : Board (Fin d)) (b : Bool) : Root d := game b (start B b)

def filter (v : Results d 1) (keep : Root d → Bool) : Results d 1 :=
  fun r x => if keep r then v r x else x

theorem skip (p : Ready B rest v) (keep : Root d → Bool)
    (yes : keep (kill B) = true) (no : ∀ b, keep (play B b) = false) :
    Ready B (request B) (filter v keep) := by
  constructor
  · intro r h
    have plain {r} (e : Hit B rest r) :
        filter v keep r (count 1) = count 1 ∧ filter v keep r (count 2) = count 2 := by
      unfold filter
      cases keep r with
      | true => exact p.hit e
      | false => exact ⟨rfl,rfl⟩
    cases h with
    | high => exact plain .high
    | low => exact plain .low
    | mix u => exact plain (.mix u)
    | game b w k =>
      unfold request at k
      subst w
      unfold filter
      rw [show keep (game b (start B b)) = false from no b]
      exact ⟨rfl,rfl⟩
  · intro r h
    unfold filter
    split
    · exact p.guard h
    · rfl
  · unfold filter
    rw [ite_eq_left yes]
    exact p.finish

/-! A candidate needs only two options. It can return the supplied
plan on its numeric argument, or that same numeric argument unchanged. -/

def bypass (p : Tm Δ Selector.Choice) (h : Tm Δ A) : Tm Δ A :=
  .lam (Selector.pickC (ren shift p) (.app (ren shift h) (.var .vz)) (.var .vz))

theorem bypass_eq {s : Supply d Δ} {r : Root d} {p : Tm Δ Selector.Choice} {b : Bool}
    (hp : Conv (sub (s r) p) (Selector.literal b)) (h : Tm Δ A) (x : Model C) :
    result s (bypass p h) r x = if b then result s h r x else x := by
  have eq := hp.semantic dark nil
  rw [eval_sub] at eq
  unfold result bypass
  rw [eval_sub,eval_sub]
  dsimp only [eval]
  funext f z
  erw [Selector.eval_pick,eval_ren]
  dsimp only [eval]
  erw [eval_ren,eq]
  cases b <;> rfl

theorem win {s : Supply d Δ} {h : Tm Δ A} (cal : Ready B rest (result s h))
    (P : Palette (Fin d)) (keep : Root d → Bool)
    (yes : keep (kill B) = true) (no : ∀ b, keep (play B b) = false)
    {p : Tm Δ Selector.Choice} (hp : ∀ r, Conv (sub (s r) p) (Selector.literal (keep r))) :
    Solves (equation B P s) (push (close (bypass p h)) empty) := by
  have e : result s (bypass p h) = filter (result s h) keep :=
    funext fun r => funext fun x => bypass_eq (hp r) h x
  change Conv (sub (push (close (bypass p h)) empty) (body s (Pack.script B P))) (numeral 2)
  rw [← Powers.recognize,Powers.observe,score,e,ready_score (skip cal keep yes no)]
  rfl

/-- The code may be computed from the parameters. It need not be
given by a single variable, or produced by any common encoder. -/
def codes (s : Supply d Δ) (z : Sub Γ Δ) (r : Root d) : Sub Γ [] :=
  fun i => sub (s r) (z i)

def Separates (B : Board (Fin d)) (u : Supply d Γ) :=
  ∀ b, ∃ t : Tm (C :: Γ) C, ¬ (Changes (u (kill B)) t ↔ Changes (u (play B b)) t)

/-- The decoders may differ for the two games. -/
theorem exposed {u : Supply d Γ} (d₀ : Selector.Small Γ) (pure : ∀ r, PureCode (u r))
    (e : Separates B u) :
    ∃ (keep : Root d → Bool) (p : Tm Γ Selector.Choice), Basic p ∧
      keep (kill B) = true ∧ (∀ b, keep (play B b) = false) ∧
      ∀ r, Conv (sub (u r) p) (Selector.literal (keep r)) := by
  classical
  let keep := fun r => decide (SameChoice (u (kill B)) (u r))
  have k : keep (kill B) = true := decide_eq_true (fun _ _ => rfl)
  have g (b) : keep (play B b) = false := by
    obtain ⟨t,ne⟩ := e b
    exact decide_eq_false (fun h => ne (not_congr (Selector.invariant d₀ h t)))
  have det (i j) (w : SameChoice (u i) (u j)) : keep i = keep j := by
    have a : SameChoice (u (kill B)) (u i) ↔ SameChoice (u (kill B)) (u j) :=
      ⟨fun h p hp => (h p hp).trans (w p hp),fun h p hp => (h p hp).trans (w p hp).symm⟩
    simp only [keep,a]
  obtain ⟨p,hp,h⟩ := Selector.classify u keep pure det
  refine ⟨keep,p,hp,k,g,fun r => ?_⟩
  rw [← h r]
  exact Selector.selects hp (pure r)

theorem defeats {s : Supply d Δ} {h : Tm Δ A} (cal : Ready B rest (result s h))
    (P : Palette (Fin d)) (z : Sub Γ Δ) (d₀ : Selector.Small Γ)
    (pure : ∀ r, PureCode (codes s z r)) (e : Separates B (codes s z)) :
    ∃ p : Tm Γ Selector.Choice, Basic p ∧
      Solves (equation B P s) (push (close (bypass (sub z p) h)) empty) := by
  obtain ⟨keep,p,hp,k,g,w⟩ := exposed d₀ pure e
  refine ⟨p,hp,win cal P keep k g ?_⟩
  intro r
  rw [sub_sub]
  exact w r

/-! Only one root slot needs to be readable. In both games the
first register is the spare value. A probe at a different slot is
therefore constant. That same probe changes in KILL. -/

def Readable (u : Supply d Γ) (j : Fin d) :=
  ∃ t : Tm (C :: Γ) C, ∀ r b, Factor.trials (u r) t b =
    some (Factor.expected r.mode (r.slots none) j b)

theorem separates {u : Supply d Γ} {j : Fin d} (k : j ≠ B.ghost) (h : Readable u j) :
    Separates B u := by
  obtain ⟨t,q⟩ := h
  intro b
  refine ⟨t,?_⟩
  have off : Paths.bit (play B b).mode ((play B b).slots none) j = false :=
    decide_eq_false k
  simp only [Changes,q,Factor.expected,off]
  change ¬ ((some 1 : Option Nat) ≠ some 2 ↔ (some 1 : Option Nat) ≠ some 1)
  decide

/-- Every board passes, including boards with no winning plan.
Only the first register needs to expose the table. -/
theorem mask_solvable {s : Supply d Δ} {h : Tm Δ A} (cal : Ready B rest (result s h))
    (P : Palette (Fin d)) (z : Sub Γ Δ) (d₀ : Selector.Small Γ)
    (pure : ∀ r, PureCode (codes s z r)) (table : ∀ j, Readable (codes s z) j) :
    Solvable (equation B P s) := by
  obtain ⟨i,hi⟩ := P.triple.other B.ghost
  obtain ⟨p,_,w⟩ := defeats cal P z d₀ pure (separates hi (table _))
  exact ⟨_,w⟩

/-! ## An explicit order-six failure

Use a three-colour board. The register takes a ternary projection
and returns the bit at that slot. Rebuild the exact guarded register
for the stop operation. The three transition arguments are arbitrary. -/

abbrev Index := o ⇒ o ⇒ o ⇒ o
abbrev Tag := Index ⇒ Selector.Choice
abbrev Child := Tag ⇒ Tag ⇒ A
abbrev Move := Tag ⇒ Tag ⇒ Child ⇒ A
abbrev Stop := Tag ⇒ A
abbrev Params := [Move,Move,Move,Stop,Tag,Tag]
abbrev Board3 := Board (Fin 3)

theorem order_six : Tag.order = 3 ∧ Child.order = 4 ∧ Stop.order = 4 ∧
    Move.order = 5 ∧ (Goal Params).order = 6 := by decide

def dead : Board3 := ⟨0,fun _ => ⟨0,fun _ => false,fun _ _ _ => none⟩⟩

theorem dead_loses : ¬ common dead := by
  rintro ⟨w,h⟩
  have e := h false
  cases w with
  | stop => cases e
  | step =>
    obtain ⟨_,k,_⟩ := e
    cases k

def index : Fin 3 → Tm Γ Index
  | 0 => .lam (.lam (.lam (.var (.vs (.vs .vz)))))
  | 1 => .lam (.lam (.lam (.var (.vs .vz))))
  | 2 => .lam (.lam (.lam (.var .vz)))

def raw (m : Mode (Fin 3)) (i : Fin 3) : Tm Γ Tag :=
  let arg (j : Fin 3) : Tm (o :: o :: Index :: Γ) o :=
    if Paths.bit m i j then .var (.vs .vz) else .var .vz
  .lam (.lam (.lam (.app (.app (.app (.var (.vs (.vs .vz))) (arg 0)) (arg 1)) (arg 2))))

theorem lookup {D : Nat → Type} (k : Constants D) (f : Assignment D Γ)
    (e : Assignment D Δ) (m : Mode (Fin 3)) (i j : Fin 3) (x y : D 0) :
    eval k f (raw m i) (eval k e (index j)) x y = if Paths.bit m i j then x else y := by
  match j with
  | 0 => cases h : Paths.bit m i 0 <;> simp only [raw,h] <;> rfl
  | 1 => cases h : Paths.bit m i 1 <;> simp only [raw,h] <;> rfl
  | 2 => cases h : Paths.bit m i 2 <;> simp only [raw,h] <;> rfl

def rebuild (t : Tm Γ Tag) : StateTm 3 Γ :=
  guardTm (pack (fun ρ x =>
    fold Powers.join (numeral 1)
      (fun j => Selector.pickC (.app (ren ρ t) (index j)) (x j) (numeral 1))
      (List.finRange 3)))

theorem rebuilds (e : Assignment Powers.Counts Γ) (f : Assignment Powers.Counts Δ)
    (m : Mode (Fin 3)) (i : Fin 3) {t : Tm Γ Tag} (p : eval dark e t = eval dark f (raw m i)) :
    eval dark e (rebuild t) = token m i := by
  rw [rebuild,eval_guard,token,tokenBody]
  apply congrArg guardBox
  apply eval_pack
  intro Θ ρ x u h
  apply fold_related (r := Denotes u) (eval_n u 1) (denotes_mul u)
  intro j
  unfold Denotes select
  funext a b
  erw [Selector.eval_pick,eval,eval_along h,p,lookup,eval_n]
  cases Paths.bit m i j <;> rfl

def stopOp (B : Board3) (m : Mode (Fin 3)) : Tm [] Stop :=
  .lam (.app (Direct.haltTm B m) (rebuild (.var .vz)))

abbrev Moves := Root 3 → Act → Tm [] Move

def give (B : Board3) (ops : Moves) (r : Root 3) : Sub Params [] :=
  push (ops r .get) (push (ops r (.put false)) (push (ops r (.put true))
    (push (stopOp B r.mode) (push (raw r.mode (r.slots (some 0)))
      (push (raw r.mode (r.slots none)) empty)))))

def spare : Tm Params Tag := .var (.vs (.vs (.vs (.vs (.vs .vz)))))

def stopNow : Tm Params A := .app (.var (.vs (.vs (.vs .vz)))) spare

theorem calibrated (B : Board3) (ops : Moves) :
    Ready B rest (result (give B ops) stopNow) := by
  have e : result (give B ops) stopNow =
      Direct.run B (canonical 0) (eval dark nil (Direct.witness 3 (.stop none))) := by
    funext r
    let v := eval dark nil (raw r.mode (r.slots none))
    let z : Assignment Powers.Counts [Tag] := extend (a := Tag) v nil
    change eval dark z (.app (Direct.haltTm B r.mode) (rebuild (.var .vz))) =
      Direct.halt B r.mode (token r.mode (r.slots none))
    rw [eval,Direct.eval_halt,rebuilds z nil r.mode (r.slots none) rfl]
  rw [e]
  exact plan_ready _ _ _

def inspectSlot (j : Fin 3) : Tm Params Selector.Choice := .app spare (index j)

theorem read_slot (B : Board3) (ops : Moves) (r : Root 3) (j : Fin 3) :
    Conv (sub (give B ops r) (inspectSlot j))
      (Selector.literal (Paths.bit r.mode (r.slots none) j)) := by
  apply by_eval
  intro e
  rw [eval_sub]
  funext x y
  refine (lookup rigid e (fun i => eval rigid e (give B ops r i))
    r.mode (r.slots none) j x y).trans ?_
  cases Paths.bit r.mode (r.slots none) j <;> rfl

/-- A closed, explicit substitution. It has no access to the game
bit or to the name of the row. It simply reads slot one. -/
def fake : Tm [] (Goal Params) := close (bypass (inspectSlot 1) stopNow)

theorem solves_dead (ops : Moves) :
    Solves (equation dead (canonical 0) (give dead ops)) (push fake empty) :=
  win (calibrated dead ops) (canonical 0) (fun r => Paths.bit r.mode (r.slots none) 1)
    rfl (fun _ => rfl) (fun r => read_slot _ _ r 1)

/-- All choices of transition terms give a false positive. The
corresponding guarded order-seven problem rejects the same board. -/
theorem counterexample (ops : Moves) :
    ¬ common dead ∧ ¬ Solvable (Direct.equation dead (canonical 0)) ∧
    Solvable (equation dead (canonical 0) (give dead ops)) :=
  ⟨dead_loses,fun h => dead_loses (Direct.converse _ _ h),_,solves_dead ops⟩

/-! Check the syntax of the example before normalization. -/

def singleAtom : Ty → Bool
  | .atom i => i == 0
  | .arr a b => singleAtom a && singleAtom b

theorem singleAtom_iff (a : Ty) : singleAtom a = true ↔ Pure a := by
  induction a with
  | atom => simp [singleAtom,Arena.Pure]
  | arr _ _ l r => simp [singleAtom,Arena.Pure,l,r]

def fits (a : Ty) := singleAtom a && decide (a.order ≤ 6)

def check : {Γ : Ctx} → {a : Ty} → Tm Γ a → Bool
  | _, a, .var _ => fits a
  | _, _, .con _ => false
  | _, a, .app f x => fits a && check f && check x
  | _, _, @Tm.lam a _ b t => fits (a ⇒ b) && check t

abbrev Within {a : Ty} (t : Tm Γ a) := Fragment.All (fun b => Pure b ∧ b.order ≤ 6) t

theorem check_iff {a : Ty} (t : Tm Γ a) : check t = true ↔ Within t := by
  unfold Within
  induction t <;> simp_all only [check,Fragment.All,fits,singleAtom_iff,
    Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true,and_assoc]

theorem stop_ok (m : Mode (Fin 3)) : check (stopOp dead m) = true := by
  cases m with
  | high | low | kill | mix | game => rfl
  | same i | group i => match i with
    | 0 | 1 | 2 => rfl

theorem raw_ok (m : Mode (Fin 3)) (i : Fin 3) : check (raw (Γ := Γ) m i) = true := by
  dsimp only [raw]
  cases Paths.bit m i 0 <;> cases Paths.bit m i 1 <;> cases Paths.bit m i 2 <;> rfl

theorem fake_ok : Within fake := (check_iff _).mp rfl

theorem check_ren {a : Ty} (t : Tm Γ a) (ρ : Ren Γ Δ) :
    check (ren ρ t) = check t := by
  induction t generalizing Δ <;> simp_all only [ren,check]

theorem invoke_ok {ops : Moves} (h : ∀ r a, Within (ops r a)) (r : Root 3) :
    check (invoke (give dead ops r)) = true := by
  have a (c) := (check_iff _).mpr (h r c)
  simp only [invoke,Params,Interpolation.feed,give,push,check,check_ren,a,stop_ok,raw_ok]
  rfl

theorem body_ok {ops : Moves} (h : ∀ r a, Within (ops r a))
    (l : List (Pack.Item (Fin 3))) : check (body (give dead ops) l) = true := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change check (.app (.app (shareStep i.1) (invoke (give dead ops i.2)))
      (body (give dead ops) l)) = true
    rw [check,check,invoke_ok h,ih]
    cases i.1 <;> rfl

def forward : Moves := fun _ _ =>
  .lam (.lam (.lam (.app (.app (.var .vz) (.var (.vs (.vs .vz)))) (.var (.vs .vz)))))

/-- A concrete one-atom, constant-free instance. The left side,
right side and the displayed solution all obey the order-six bound. -/
theorem all_six :
    let q := equation dead (canonical 0) (give dead forward)
    Within q.lhs ∧ Within q.rhs ∧ Within fake ∧ Solves q (push fake empty) :=
  ⟨(check_iff _).mp (body_ok (ops := forward) (fun _ _ => (check_iff _).mp rfl) _),
    (check_iff _).mp rfl,fake_ok,solves_dead forward⟩

/-- A separate finite check using only the three counter levels.
Row numbers start at zero. -/
def misses (keep : Root 3 → Bool) : List Nat :=
  let f := wire (n := 1) dead (canonical 0) (.stop none)
  ((Pack.script dead (canonical 0)).zipIdx.filter (fun (i,_) =>
    (Pack.step i.1 (if keep i.2 then f i.2 else id) Level.two).num != 2)).map Prod.snd

theorem controls :
    (Pack.script dead (canonical 0)).length = 44 ∧
    misses (fun _ => false) = [0] ∧
    misses (fun _ => true) = [3,4] ∧
    misses (fun r => Paths.bit r.mode (r.slots none) 1) = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

end Matching.Adversary.Bypass
