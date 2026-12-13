import CallTags

/-! Two tests of the support bound. First, a single output head can
    require every permission on a path. Second, denying permission does
    not make a functional argument act like a projection. -/
namespace Matching.Permissions.Checks

abbrev O := Ty.atom 0
def layer : Nat → Ty
  | 0 => O
  | n+1 => (layer n ⇒ O) ⇒ O

variable {Γ : Ctx}

/-- The long input is λd.U (λk.k (… (λk.k d))). -/
def feed : (n : Nat) → {Γ : Ctx} → Var Γ O → Tm Γ (layer n)
  | 0, _, x => .var x
  | n+1, _, x => .lam (.app (.var .vz) (feed n (.vs x)))

def left (n : Nat) : Tm [layer n ⇒ O] (O ⇒ O) :=
  .lam (.app (.var (.vs .vz)) (feed n .vz))

def chain (n : Nat) : Problem :=
  ⟨[layer n ⇒ O],O ⇒ O,left n,.lam (.var .vz)⟩

def takeArg : {Γ : Ctx} → (n : Nat) → Tm Γ (layer n ⇒ O)
  | _, 0 => .lam (.var .vz)
  | _, n+1 => .lam (.app (.var .vz) (takeArg n))

def sample (n : Nat) : Candidate (chain n) := push (takeArg n) empty

theorem feed_long (n : Nat) (x : Var Γ O) : Long (feed n x) := by
  induction n generalizing Γ with
  | zero => exact .base (.var _)
  | succ n ih => exact .lam (.base (.app (.var _) (ih _)))

theorem take_long (n : Nat) : Long (takeArg (Γ := Γ) n) := by
  induction n generalizing Γ with
  | zero => exact .lam (.base (.var _))
  | succ n ih => exact .lam (.base (.app (.var _) ih))

theorem feed_depth (n : Nat) (x : Var Γ O) : depth (code (feed n x)) = n := by
  induction n generalizing Γ with
  | zero => rfl
  | succ n ih => simp [feed,code,depth,ih]

theorem ordinary (n : Nat) : Normal (chain n) (left n) := by
  have l : Long (left n) := .lam (.base (.app (.var _) (feed_long n _)))
  exact ⟨.refl _,l,((Tally.long_code _).1 l).symm⟩

theorem price (n : Nat) : budget (chain n) = n+1 := by
  rw [budget,← (ordinary n).2.2]
  change max 1 (depth (code (left n))) * 1 = n+1
  simp [left,code,depth,feed_depth]

def later (z : Tag) := step true (step false z)

def path : Nat → Tag → List Tag
  | 0, z => [step false z]
  | n+1, z => step false (step false z) :: path n (later z)

theorem length (n : Nat) (z : Tag) : (path n z).length = n+1 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih _)

theorem after (n : Nat) (z x : Tag) (p : x ∈ path n z) : z.2.length < x.2.length := by
  induction n generalizing z with
  | zero =>
    rw [path,List.mem_singleton] at p
    subst x
    exact Nat.lt_succ_self _
  | succ n ih =>
    rcases List.mem_cons.mp p with rfl|q
    · simp [step]; omega
    · exact Nat.lt_trans (by simp [later,step]; omega) (ih _ q)

theorem distinct (n : Nat) (z : Tag) : (path n z).Nodup := by
  induction n generalizing z with
  | zero => simp [path]
  | succ n ih =>
    refine List.nodup_cons.mpr ⟨fun q => ?_,ih _⟩
    have h := after n (later z) _ q
    exact Nat.lt_irrefl _ h

theorem execute (m : Mask) (j : Nat) (n : Nat) (z : Tag) (e : Env Γ)
    {Δ : Ctx} (u : Env Δ) (x : Var Δ O) (r : Bool) :
    answer j m e z (takeArg n) (fun t => input j u (r && t) (feed n x)) =
    u x (r && (path n z).all m) := by
  induction n generalizing Γ Δ z r with
  | zero => rw [path,List.all_cons,List.all_nil,Bool.and_true]; rfl
  | succ n ih =>
    let f := fun t => input j u (r && t) (feed (n+1) x)
    let w := fun _ : Bool => answer j m (add f e) (later z) (takeArg n)
    let t := m (step false (step false z))
    change answer j m (add f e) (later z) (takeArg n)
      (fun b => input j (add w u) ((r && t) && b) (feed n (.vs x))) = _
    rw [ih]
    simp only [path,List.all_cons,add,t,Bool.and_assoc]

theorem tight (n : Nat) (m : Mask) :
    Hits (chain n) (left n) (sample n) m ↔ Covers m (path n (0,[])) := by
  let e : Env [O,layer n ⇒ O] := add (a := O) (fun b => allow 0 O b (fun _ => .var 0)) (assign 0 (sample n) m)
  change Code.lam (answer 0 m closed (0,[]) (takeArg n)
    (fun t => input 0 e (true && t) (feed n .vz)) 1) = Code.lam (.var 0) ↔ _
  rw [execute]
  change Code.lam (allow 0 O (true && (path n (0,[])).all m) (fun _ => .var 0) 1) =
    Code.lam (.var 0) ↔ _
  rw [← show (path n (0,[])).all m = true ↔ Covers m (path n (0,[])) from List.all_eq_true]
  cases (path n (0,[])).all m <;> simp [allow,blank]

theorem attained (n : Nat) :
    Solves (chain n) (sample n) ∧ budget (chain n) = n+1 ∧
    ∀ ys, Hits (chain n) (left n) (sample n) (enabled ys) → n+1 ≤ ys.length := by
  have q : LongAnswers (chain n) (sample n) := by
    intro a i
    change Var [layer n ⇒ O] a at i
    cases i with
    | vz => exact take_long _
    | vs x => cases x
  have e (ys : List Tag) := (tight n (enabled ys)).trans (on_iff ys)
  refine ⟨sound (ordinary n) q ((e _).mpr (fun _ p => p)),price _,fun ys w => ?_⟩
  exact Nat.le_trans (Nat.le_of_eq (length n (0,[])).symm)
    ((distinct _ _).length_le_of_subset ((e _).mp w))

abbrev D := O ⇒ O
abbrev R := D ⇒ O
abbrev H := R ⇒ O
abbrev U := H ⇒ O

/-- h k = k (λa. k (λb. a)). The second call uses the first argument. -/
def passed : Tm (R :: Γ) D :=
  .lam (.app (.var (.vs .vz)) (.lam (.var (.vs .vz))))

def reenter : Tm Γ H := .lam (.app (.var .vz) passed)

/-- b x = x (λy. F (y d)). -/
def body : Tm [H] R :=
  .lam (.app (.con 1 : Tm _ D) (.app (.var .vz) (.con 0)))

def callback : Tm [] U := .lam (.app (.var .vz) body)

def trial : Tm [U] O := .app (.var .vz) reenter
def twice : Problem :=
  ⟨[U],O,trial,.app (.con 1 : Tm _ D) (.app (.con 1 : Tm _ D) (.con 0))⟩
def chosen : Candidate twice := push callback empty

/-- Only the occurrences of F and d. -/
def keep : List Tag :=
  [(0,[false,false,true,false]),(0,[true,true,false,true,false])]

theorem copied :
    Solves twice chosen ∧ needed twice chosen = keep ∧ Hits twice trial chosen (enabled keep) ∧
    ¬ Hits twice trial chosen (enabled [keep.head!]) ∧
    ¬ Hits twice trial chosen (enabled [keep.getLast!]) := by
  refine ⟨conv_iff.mpr rfl, rfl, rfl, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h

/-- The functional argument y of the first callback, with the
    permission at x off. It still invokes k. Even with y off this
    sends a ground input t to F t. -/
def initial : Env [U] := assign 2 chosen (enabled keep)

def supplied (b : Bool) : Value H := input 2 initial (true && b) reenter

def actual (_ : Bool) : Value R :=
  answer 2 (enabled keep) (add supplied closed) (0,[true,false]) body

def first (b : Bool) : Value D := input 2 (add actual initial) (false && b) passed

def captured (z : Bool → Spine) : Spine := first false z

theorem entry :
    run 2 trial chosen (enabled keep) = supplied false actual 0 ∧
    supplied false actual = actual false first ∧
    ∀ n, actual false first n = .app O (.con 1) (captured (fun _ _ => .con 0) n) :=
  ⟨rfl,rfl,fun _ => rfl⟩

theorem emits (s : Spine) (n : Nat) : captured (fun _ => s) n = .app O (.con 1) (s n) :=
  rfl

theorem neither :
    (¬ ∃ c, ∀ s : Spine, captured (fun _ => s) 0 = c) ∧
    (¬ ∀ s : Spine, captured (fun _ => s) 0 = s 0) := by
  constructor
  · rintro ⟨_,p⟩
    have e := (p (fun _ => .con 0)).trans (p (fun _ => .con 1)).symm
    rw [emits,emits] at e
    cases e
  · intro p
    have e := p (fun _ => .con 0)
    rw [emits] at e
    cases e

end Matching.Permissions.Checks
