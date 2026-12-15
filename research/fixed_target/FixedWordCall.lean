import FixedWordChild

/-! # One call at the target with a single closed child

For any equation p[y] = J ask λh. Z (λy. p[y] h) = J.
The converse must allow y to use Z's argument again under binders.
A three-way relation determines which copy of h produced success. -/
namespace Matching.Fixed.Functional.Child

open Adversary
open Adversary.Powers (Counts Model dark nil black)
open Scan (O D One)
open Marker (plug)
variable {Γ Δ : Ctx} {S T : Ty}

/-- When both observers are enabled, any successful result must stay
successful with one observer disabled. A returned pin survives both ways. -/
def Trace : (a : Ty) → Model a → Model a → Model a → Prop
  | .atom _, x, y, z =>
    (x = green → y = green ∨ z = green) ∧ (x = pin → y = pin ∧ z = pin)
  | .arr a b, f, g, h => ∀ x y z, Trace a x y z → Trace b (f x) (g y) (h z)

theorem off_trace (a : Ty) : Trace a (black a) (black a) (black a) := by
  induction a with
  | atom => exact ⟨fun e => (nomatch e),fun e => nomatch e⟩
  | arr _ _ _ ih => exact fun _ _ _ _ => ih

theorem trace_term (t : Tm Γ S) (l m r : Assignment Counts Γ)
    (h : ∀ {a} (i : Var Γ a), Trace a (l i) (m i) (r i)) :
    Trace S (eval dark l t) (eval dark m t) (eval dark r t) := by
  induction t with
  | var i => exact h i
  | con => exact off_trace _
  | app _ _ a b => exact a l m r h _ _ _ (b l m r h)
  | lam _ ih =>
    intro x y z p
    apply ih (extend x l) (extend y m) (extend z r)
    intro a i
    cases i with
    | vz => exact p
    | vs i => exact h i

theorem test_pin (x y z : Model D) (s : Trace D x y z) (q : read x = green) :
    read y = green ∧ read z = green := by
  have p : Trace Scan.O pin pin pin := ⟨fun h => .inl h,fun _ => ⟨rfl,rfl⟩⟩
  have e : x pin = pin := by
    unfold read at q
    split at q
    · assumption
    · cases q
  obtain ⟨u,v⟩ := (s pin pin pin p).2 e
  simp [read,u,v]

theorem first : Trace H read read (black H) := by
  intro x y z p
  exact ⟨fun q => .inl (test_pin x y z p q).1,fun h => (read_hides _ h).elim⟩

theorem second : Trace H read (black H) read := by
  intro x y z p
  exact ⟨fun q => .inr (test_pin x y z p q).2,fun h => (read_hides _ h).elim⟩

def live : Assignment Counts [H] := extend (D := Counts) (a := H) read nil
def shut : Sub [H] [] := push (.con 0) empty
def closedEnv : Assignment Counts [H] := fun j => eval dark nil (shut j)

theorem separate (t : Tm [H] P) (p : eval dark live t read = green)
    (h : eval dark live t (black H) ≠ green) : Conv (sub shut t) J := by
  have c := trace_term t live live closedEnv (by
    intro a i
    cases i with
    | vz => exact first
    | vs i => cases i)
  apply (test _).mp
  rw [eval_sub]
  exact ((c _ _ _ second).1 p).resolve_left h

/-- Only term-denoted arguments may be passed to a safe function. -/
def Named (a : Ty) (x : Model a) := ∃ t : Tm [H] a, eval dark live t = x

def Safe : (a : Ty) → Model a → Prop
  | .atom _, v => v ≠ green
  | .arr a b, f => ∀ x, Named a x → Safe a x → Safe b (f x)

theorem named (t : Tm Γ S) (e : Assignment Counts Γ)
    (h : ∀ {a} (i : Var Γ a), Named a (e i)) : Named S (eval dark e t) := by
  let σ : Sub Γ [H] := fun i => Classical.choose (h i)
  refine ⟨sub σ t,?_⟩
  rw [eval_sub]
  congr 1
  funext _ i
  exact Classical.choose_spec (h i)

theorem safe_black (a : Ty) : Safe a (black a) := by
  induction a with
  | atom => exact fun e => nomatch e
  | arr _ _ _ ih => exact fun _ _ _ => ih

theorem safe (t : Tm Γ S) (e : Assignment Counts Γ)
    (d : ∀ {a} (i : Var Γ a), Named a (e i))
    (h : ∀ {a} (i : Var Γ a), Safe a (e i)) : Safe S (eval dark e t) := by
  induction t with
  | var i => exact h i
  | con => exact safe_black _
  | app _ x a b => exact a e d h _ (named x e d) (b e d h)
  | lam _ ih =>
    intro x q p
    apply ih (extend x e)
    · intro _ i
      cases i with
      | vz => exact q
      | vs i => exact d i
    · intro _ i
      cases i with
      | vz => exact p
      | vs i => exact h i

def send (p : Tm [T] P) : Model (Ask T) :=
  fun y => eval dark (extend y nil) p read

theorem send_safe (p : Tm [T] P) (h : ¬ Solvable ⟨[T],P,p,J⟩) : Safe (Ask T) (send p) := by
  rintro _ ⟨u,rfl⟩ s v
  have a : Safe P (eval dark live (plug u p)) := by
    rw [Marker.eval_plug dark live u p nil]
    apply safe
    · intro _ i
      cases i with
      | vz => exact ⟨u,rfl⟩
      | vs i => cases i
    · intro _ i
      cases i with
      | vz => exact s
      | vs i => cases i
  have e := separate (plug u p) (by rw [Marker.eval_plug dark live u p nil]; exact v)
    (a _ ⟨.con 0,rfl⟩ (safe_black _))
  rw [plug,sub_sub] at e
  exact h ⟨_,e⟩


def argument (p : Tm [T] P) : Tm [H] (Ask T) :=
  .lam (.app (ren (rlift Numeral.keep) p) (.var (.vs .vz)))

def outer (u : Tm [H] (Ask T)) : Tm [Judge T] P :=
  .lam (.app (.var (.vs .vz)) (ren (rlift shift) u))

def task (p : Tm [T] P) : Problem := ⟨[Judge T],P,outer (argument p),J⟩

theorem eval_arg (p : Tm [T] P) : eval dark live (argument p) = send p := by
  funext y
  let e := @extend [H] T Counts y live
  have h : (fun {b} (j : Var [T] b) => e (rlift Numeral.keep j)) = @extend [] T Counts y nil := by
    funext _ j
    cases j with
    | vz => rfl
    | vs i => cases i
  change eval dark e (ren (rlift Numeral.keep) p) read = _
  rw [eval_ren,h]
  rfl

theorem solves_iff (p : Tm [T] P) (σ : Sub [Judge T] []) :
    Solves (task p) σ ↔ eval dark nil (σ .vz) (send p) = green := by
  change Conv (sub σ (outer (argument p))) J ↔ _
  rw [← test,eval_sub,← eval_arg]
  let e := @extend [Judge T] H Counts read (fun i => eval dark nil (σ i))
  have he : (fun {b} (j : Var [H] b) => e (rlift shift j)) = @live := by
    funext _ j
    cases j with
    | vz => rfl
    | vs j => cases j
  change eval dark nil (σ .vz) (eval dark e (ren (rlift shift) (argument p))) = _ ↔ _
  rw [eval_ren,he]

theorem choose (p : Tm [T] P) {t : Tm [] T} (h : Conv (plug t p) J) :
    Solves (task p) (push (Marker.choose 0 t) empty) := by
  apply (solves_iff _ _).mpr
  have k := (test _).mpr h
  rw [Marker.eval_plug dark nil t p nil] at k
  change send p (eval dark (extend (send p) nil) (sub empty t)) = green
  erw [Marker.closed dark _ t nil]
  exact k

theorem one_call (p : Tm [T] P) :
    Solvable (task p) ↔ Solvable ⟨[T],P,p,J⟩ := by
  constructor
  · rintro ⟨σ,h⟩
    apply Classical.byContradiction
    intro k
    have s := safe (σ .vz) nil (fun i => nomatch i) (fun i => nomatch i)
    exact s _ ⟨argument p,eval_arg p⟩ (send_safe p k) ((solves_iff _ _).mp h)
  · rintro ⟨σ,h⟩
    have e : Conv (plug (σ .vz) p) J := by
      erw [plug,one_sub (S := T) σ]
      exact h
    exact ⟨_,choose p e⟩

theorem single (v : Tm [H] (Ask T)) :
    Marker.calls (code (outer v)) = 1 ∧ Marker.calls (nf (outer v)) = 1 := by
  let ρ : Ren [H] [H,Judge T] := fun i => rlift shift i
  have k : ∀ {a} (x : Var [H] a), 0 < (ρ x).level := by
    intro a x
    cases x with
    | vz => exact Nat.succ_pos _
    | vs x => cases x
  unfold outer
  erw [Marker.nf_lam]
  change 1 + Marker.calls (code (ren ρ v)) = 1 ∧ 1 + Marker.calls (nf (ren ρ v)) = 1
  rw [Marker.before v ρ k (Nat.succ_pos _),Marker.after_readback v ρ k (Nat.succ_pos _)]
  exact ⟨rfl,rfl⟩

theorem pure_task {p : Tm [T] P} (a : One T) (b : Uses [] p) :
    Uses [] (task p).lhs ∧ Uses [] (task p).rhs := by
  have k : One H := ⟨unary_ok,atom_ok⟩
  have l : Uses [] (argument p) := ⟨a,(uses_ren _ _ _).mpr b,k⟩
  exact ⟨⟨k,⟨⟨a,atom_ok⟩,atom_ok⟩,(uses_ren _ _ _).mpr l⟩,
    ⟨k,k,atom_ok,atom_ok⟩⟩

theorem pure_witness {p : Tm [T] P} (a : One T) (h : PureSolution ⟨[T],P,p,J⟩) :
    PureSolution (task p) := by
  obtain ⟨σ,v,b⟩ := h
  have e : Conv (plug (σ .vz) p) J := by
    erw [plug,one_sub (S := T) σ]
    exact v
  refine ⟨_,choose p e,?_⟩
  intro _ i
  cases i with
  | vz => exact pure_supply _ a (b .vz)
  | vs i => cases i

end Matching.Fixed.Functional.Child
