import AdvSwitchTable
import AdvQueueMachine

/-! # Forcing projections with three colours -/

/-! Three-input Church operations and their tests. Every operation
passing the diagonal selects one fixed place on positive arguments. -/
namespace Matching.Adversary.Colours

open Trim
open Powers (numeral fixes)

abbrev P := C ⇒ C ⇒ C ⇒ C
abbrev Mask := Hue → Bool

variable {Γ : Ctx}

def call (t : Tm Γ P) (s : Hue → Tm Γ C) : Tm Γ C :=
  .app (.app (.app t (s 0)) (s 1)) (s 2)

def numbers (x : Hue → Nat) : Hue → Tm Γ C := fun i => numeral (x i + 1)

def selects (t : Tm [] P) (i : Hue) :=
  ∀ x : Hue → Nat, Conv (call t (numbers x)) (numeral (x i + 1))

def plug (m : Mask) (z : Tm Γ C) (i : Hue) := if m i then z else one

def project (m : Mask) : Tm Γ (P ⇒ A) :=
  .lam (.lam (call (.var (.vs .vz)) (plug m (.var .vz))))

def arm (t : Tm Γ P) (m : Mask) := Tm.app (project m) t
def dia (t : Tm Γ P) := arm t (fun _ => true)
def singleM (i : Hue) : Mask := fun j => decide (i = j)
def others (i : Hue) : Mask := fun j => !singleM i j

theorem arm_eq (t : Tm Γ P) (m : Mask) (z : Tm Γ C) :
    Conv (.app (arm t m) z) (call t (plug m z)) := by
  apply by_eval
  intro e
  simp only [arm,project,call,plug,eval]
  cases m 0 <;> cases m 1 <;> cases m 2 <;> rfl

theorem first (t : Tm [] P) (m : Mask) :
    Conv (.app (arm t m) one) (call t (fun _ => one)) := by
  have e : plug m (one (Γ := [])) = fun _ => one := by
    funext i
    simp [plug]
  exact (arm_eq t m one).trans (by rw [e]; exact .refl _)

theorem second {t : Tm [] P} {i : Hue} (p : selects t i) (m : Mask) :
    Conv (.app (arm t m) two) (scale (m i)) := by
  let x (c : Hue) := if m c then 1 else 0
  have e : plug m (two (Γ := [])) = numbers x := by
    funext c
    cases h : m c <;> simp [plug,numbers,x,h] <;> rfl
  apply (arm_eq t m two).trans
  rw [e]
  apply (p x).trans
  unfold x
  cases m i <;> exact .refl _

theorem dia_fixes (t : Tm [] P) :
    fixes (dia t) ↔ ∃ i, selects t i := by
  let body : Tm (Powers.vector 3) C :=
    .app (.app (.app (sub empty t) (.var .vz)) (.var (.vs .vz))) (.var (.vs (.vs .vz)))
  have eq (x : Hue → Nat) : sub (Powers.actual x) body = call t (numbers x) := by
    unfold body
    change call (sub (Powers.actual x) (sub empty t)) (numbers x) = _
    rw [Powers.closed_sub]
  have a : Conv (.app (dia t) one) (sub (Powers.actual Powers.ones) body) := by
    rw [eq]
    exact first _ _
  have b : Conv (.app (dia t) two) (sub (Powers.actual Powers.twos) body) := by
    rw [eq]
    exact arm_eq _ _ _
  constructor
  · intro h
    obtain ⟨i,r⟩ := (Powers.calibrated body).mp ⟨a.symm.trans h.1,b.symm.trans h.2⟩
    exact ⟨i,fun x => by rw [← eq]; exact r x⟩
  · rintro ⟨i,p⟩
    exact ⟨(first _ _).trans (p Powers.ones),second p _⟩

def exclusive (t : Tm Γ P) (i : Hue) : Tm Γ C :=
  Powers.join (.app (dia t) one)
    (.app (arm t (singleM i)) (.app (arm t (others i)) two))

theorem excludes (t : Tm [] P) (i : Hue) (p : Conv (exclusive t i) one) :
    Conv (.app (arm t (singleM i)) two) one ∨ Conv (.app (arm t (others i)) two) one := by
  obtain ⟨a,b⟩ := (Powers.join_one _ _).mp p
  have d (m : Mask) : Branch.neutral (arm t m) :=
    (first t m).trans ((first _ _).symm.trans a)
  rcases Branch.propagate _ (d (singleM i)) with h|h
  · exact Or.inl (h two ⟨1,.refl _⟩)
  · have q := Branch.preserves _ (d (others i)) two ⟨1,.refl _⟩
    exact Or.inr ((h _ q).2 b)

end Matching.Adversary.Colours

/-! Three switches specify a set of colours. Singletons act as
projections. Turning on additional switches cannot lower a count. -/
namespace Matching.Adversary.Colours

open Trim
open Powers (numeral fixes observe recognize eval_numeral)
open Switch (E)

variable {Γ : Ctx}

def knob (b : Bool) : Tm Γ A := if b then E else N

def triple : Tm Γ (A ⇒ A ⇒ A ⇒ P) :=
  .lam (.lam (.lam (.lam (.lam (.lam
    (Powers.join (.app (.var (.vs (.vs (.vs (.vs (.vs .vz)))))) (.var (.vs (.vs .vz))))
      (Powers.join (.app (.var (.vs (.vs (.vs (.vs .vz))))) (.var (.vs .vz)))
        (.app (.var (.vs (.vs (.vs .vz)))) (.var .vz)))))))))

def code (m : Mask) : Tm Γ P :=
  .app (.app (.app triple (knob (m 0))) (knob (m 1))) (knob (m 2))

theorem decode (m : Mask) (x : Hue → Tm Γ C) :
    Conv (call (code m) x) (Powers.join (.app (knob (m 0)) (x 0))
      (Powers.join (.app (knob (m 1)) (x 1)) (.app (knob (m 2)) (x 2)))) := by
  apply by_eval
  intro e
  rfl

theorem id_power {α : Type} (n : Nat) (x : α) : Powers.power id n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem active (n : Nat) :
    Conv (Γ := Γ) (.app E (numeral n)) (numeral n) := by
  apply by_eval
  intro e
  funext f x
  change eval rigid e (numeral n)
    (fun y => f (eval rigid e (numeral n) id y)) x = _
  have k : (fun y => f (eval rigid e (numeral n) id y)) = f := by
    funext y
    erw [eval_numeral,id_power]
  rw [k]

theorem inactive (n : Nat) :
    Conv (Γ := Γ) (.app N (numeral (n+1))) one := by
  apply by_eval
  intro e
  funext f x
  change eval rigid e (numeral (n+1))
    (fun _ => f (eval rigid e (numeral (n+1)) id x)) x = f x
  have k : eval rigid e (numeral (n+1)) id x = x := by erw [eval_numeral,id_power]
  erw [k,eval_numeral]
  rfl

theorem triple_congr {s t u a b c : Tm Γ C} (p : Conv s a) (q : Conv t b) (r : Conv u c) :
    Conv (Powers.join s (Powers.join t u)) (Powers.join a (Powers.join b c)) :=
  Conv.app (Conv.app (.refl _) p) (Conv.app (Conv.app (.refl _) q) r)

theorem singleton (i : Hue) : selects (code (singleM i)) i := by
  intro x
  apply (decode _ _).trans
  have e : ∀ j : Hue, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases e i with rfl|rfl|rfl
  · apply (triple_congr (active _) (inactive _) (inactive _)).trans
    apply by_eval; intro v; rfl
  · apply (triple_congr (inactive _) (active _) (inactive _)).trans
    apply by_eval; intro v; rfl
  · apply (triple_congr (inactive _) (inactive _) (active _)).trans
    apply by_eval; intro v; rfl

theorem unit (m : Mask) : Conv (call (code m) (fun _ => one)) (one (Γ := [])) := by
  have h (i) : Conv (Γ := []) (.app (knob (m i)) one) one := by
    cases m i
    · exact inactive 0
    · exact active 1
  exact (decode _ _).trans ((triple_congr (h 0) (h 1) (h 2)).trans (conv_iff.mpr rfl))

theorem reset (m a : Mask) (d : ∀ i, a i = true → m i = false)
    (t : Tm [] C) (p : Branch.positiveC t) : Conv (.app (arm (code m) a) t) one := by
  have h (i) : Conv (.app (knob (m i)) (plug a t i)) one := by
    unfold plug
    split
    · next r =>
      rw [d i r]
      obtain ⟨n,q⟩ := p
      exact (Conv.app (.refl _) q).trans (inactive n)
    · cases m i
      · exact inactive 0
      · exact active 1
  exact (arm_eq _ _ _).trans ((decode _ _).trans
    ((triple_congr (h 0) (h 1) (h 2)).trans (conv_iff.mpr rfl)))

theorem valid_mask (i : Hue) {m : Mask} (k : m = singleM i ∨ m = others i) :
    Conv (Γ := []) (exclusive (code m) i) one := by
  have h (a) : Branch.neutral (arm (code m) a) := (first _ _).trans (unit _)
  apply (Powers.join_one _ _).mpr
  refine ⟨h _,?_⟩
  rcases k with rfl|rfl
  · have s := reset (singleM i) (others i) (fun j => by simp [others]) two ⟨1,.refl _⟩
    exact (Conv.app (.refl _) s).trans (h _)
  · apply reset _ _ (fun j => by simp [others])
    exact Branch.preserves _ (h _) two ⟨1,.refl _⟩

end Matching.Adversary.Colours

/-! Monotonicity at the structured Church observations on arbitrary
bodies, even when some positions carry two colours. -/
namespace Matching.Adversary.Colours

open Trim
open Switch (Run lo hi Safe Supply action)
open Powers (dark nil observe recognize)

abbrev Profile (n : Nat) := Fin n → Mask

def context : Nat → Ctx → Ctx
  | 0, Γ => Γ
  | n+1, Γ => P :: context n Γ

abbrev Scope (n : Nat) := context n []
variable {Γ : Ctx} {n : Nat}

def feed : {n : Nat} → (Fin n → Tm [] P) → Sub Γ [] → Sub (context n Γ) []
  | 0, _, σ => σ
  | n+1, f, σ => push (f 0) (feed (n := n) (fun i => f i.succ) σ)

def row (x : Profile n) : Sub (Scope n) [] := feed (fun i => code (x i)) empty

def below (x y : Profile n) := ∀ i j, x i j = true → y i j = true

def ramp (a b : Bool) (s : Run Unit) : Tm [] A :=
  if a = b then knob a else action () s

theorem ramp_safe (a b : Bool) : Safe (fun s _ => eval dark nil (ramp a b s)) := by
  by_cases h : a = b
  · simp only [ramp,h,ite_true]; exact Switch.closed _
  · simp only [ramp,h,ite_false]; exact Switch.action_safe _

theorem ramp_low {a b : Bool} (h : a = true → b = true) : ramp a b lo = knob a := by
  cases a <;> cases b <;> first | rfl | exact (Bool.false_ne_true (h rfl)).elim

theorem ramp_high {a b : Bool} (h : a = true → b = true) : ramp a b hi = knob b := by
  cases a <;> cases b <;> first | rfl | exact (Bool.false_ne_true (h rfl)).elim

def change (m l : Mask) (s : Run Unit) : Tm [] P :=
  .app (.app (.app triple (ramp (m 0) (l 0) s)) (ramp (m 1) (l 1) s)) (ramp (m 2) (l 2) s)

def move (x y : Profile n) (s : Run Unit) : Sub (Scope n) [] :=
  feed (fun i => change (x i) (y i) s) empty

theorem move_safe (x y : Profile n) : Supply (move x y) := by
  induction n with
  | zero => intro _ i; cases i
  | succ n ih =>
    intro _ i
    cases i with
    | vz =>
      exact (((Switch.closed triple).ap (ramp_safe _ _)).ap (ramp_safe _ _)).ap (ramp_safe _ _)
    | vs j => exact ih (fun i => x i.succ) (fun i => y i.succ) j

theorem lower (x y : Profile n) (p : below x y) : @move n x y lo = @row n x := by
  have e : (fun i => change (x i) (y i) lo) = fun i => code (Γ := []) (x i) := by
    funext i
    rw [change,ramp_low (p i 0),ramp_low (p i 1),ramp_low (p i 2)]
    rfl
  unfold move row
  rw [e]

theorem upper (x y : Profile n) (p : below x y) : @move n x y hi = @row n y := by
  have e : (fun i => change (x i) (y i) hi) = fun i => code (Γ := []) (y i) := by
    funext i
    rw [change,ramp_high (p i 0),ramp_high (p i 1),ramp_high (p i 2)]
    rfl
  unfold move row
  rw [e]

def value (v : Tm (Scope n) P) (x : Profile n) := sub (row x) v

theorem no_drop (v : Tm (Scope n) P) (m : Mask) {x y : Profile n} (p : below x y)
    (a : Conv (.app (arm (value v x) m) two) two)
    (b : Conv (.app (arm (value v y) m) two) one) : False := by
  let t : Tm (Scope n) C := .app (.app (sub empty (project m)) v) two
  have k (z : Profile n) : sub (row z) t = .app (arm (value v z) m) two := by
    change Tm.app (.app (sub (row z) (sub empty (project m))) _) two = _
    rw [Powers.closed_sub]
    rfl
  have d : Switch.Curve (fun s => observe (sub (move x y s) t)) :=
    Switch.measured _ (move_safe x y) _
  have l : observe (sub (move x y lo) t) = some 2 := by
    rw [lower _ _ p,k]
    exact recognize.mpr a
  have r : observe (sub (move x y hi) t) = some 1 := by
    rw [upper _ _ p,k]
    exact recognize.mpr b
  have := d.rises l r
  omega

end Matching.Adversary.Colours

/-! Tests capable of being aggregated by composition. A body that
passes them acts as one fixed input on all single-colour assignments. -/
namespace Matching.Adversary.Colours

open Trim
open Powers (fixes)

variable {n : Nat}

def plain (u : Pattern n) : Profile n := fun i => singleM (u i)

def split (c : Hue) (x : Fin n → Bool) : Profile n :=
  fun i => if x i then singleM c else others c

def Same (u v : Pattern n) (c : Hue) := ∀ i, u i = c ↔ v i = c

theorem covers (u v : Pattern n) (c : Hue) (h : Same u v c) :
    below (plain v) (split c (fun i => decide (u i = c))) := by
  intro i j p
  have r : v i = j := of_decide_eq_true p
  subst j
  unfold split
  split
  · next k =>
    have a := (h i).mp (of_decide_eq_true k)
    simp [singleM,a]
  · next k =>
    have a : c ≠ v i := fun e => k (decide_eq_true ((h i).mpr e.symm))
    simp [others,singleM,a]

structure Checked (t : Tm (Scope n) P) : Prop where
  ordinary : ∀ u, fixes (dia (value t (plain u)))
  agrees : ∀ c, fixes (arm (value t (plain (fun _ => c))) (singleM c))
  grouped : ∀ c u, Conv (exclusive (value t (split c u)) c) one

def Picks (t : Tm (Scope n) P) (j : Fin n) :=
  ∀ u : Pattern n, selects (value t (plain u)) (u j)

theorem unanimous {t : Tm (Scope n) P} (p : Checked t) {f : Pattern n → Hue}
    (k : ∀ u, selects (value t (plain u)) (f u)) (c : Hue) : f (fun _ => c) = c := by
  by_cases e : f (fun _ => c) = c
  · exact e
  · have a := second (k (fun _ => c)) (singleM c)
    have h : singleM c (f (fun _ => c)) = false := by simp [singleM,Ne.symm e]
    rw [h] at a
    cases (a.symm.trans (p.agrees c).2).same_nf

theorem independent {t : Tm (Scope n) P} (p : Checked t) {f : Pattern n → Hue}
    (k : ∀ u, selects (value t (plain u)) (f u))
    (u v : Pattern n) (c : Hue) (r : f u = c) (h : Same u v c) : f v = c := by
  apply Classical.byContradiction
  intro e
  let s := fun i => decide (u i = c)
  have a := second (k u) (singleM c)
  have b := second (k v) (others c)
  have x : singleM c (f u) = true := by simp [singleM,r]
  have y : others c (f v) = true := by simp [others,singleM,Ne.symm e]
  rw [x] at a
  rw [y] at b
  rcases excludes _ _ (p.grouped c s) with w|w
  · exact no_drop _ _ (covers u u c (fun _ => Iff.rfl)) a w
  · exact no_drop _ _ (covers u v c h) b w

/-- The selected position works for all patterns and, in each returned
operation, all triples of positive Church numerals. -/
theorem choose_input (t : Tm (Scope n) P) (p : Checked t) : ∃ j, Picks t j := by
  have g (u : Pattern n) := (dia_fixes _).mp (p.ordinary u)
  let f (u) := Classical.choose (g u)
  have k (u) : selects (value t (plain u)) (f u) := Classical.choose_spec (g u)
  have l : Law f := ⟨unanimous p k,independent p k⟩
  obtain ⟨j,h⟩ := position l
  exact ⟨j,fun u => by rw [← h u]; exact k u⟩

def slot : {n : Nat} → Fin n → Var (Scope n) P
  | n+1, i => Fin.cases .vz (fun j => .vs (slot (n := n) j)) i

theorem slot_read (i : Fin n) (x : Profile n) :
    value (.var (slot i)) x = code (x i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i (fun j => x j.succ)

theorem works (i : Fin n) : Checked (.var (slot i)) := by
  constructor
  · intro u
    rw [slot_read,dia_fixes]
    exact ⟨_,singleton (u i)⟩
  · intro c
    rw [slot_read]
    have k := second (singleton c) (singleM c)
    rw [show singleM c c = true by simp [singleM]] at k
    exact ⟨(first _ _).trans (unit _),k⟩
  · intro c u
    rw [slot_read]
    apply valid_mask
    unfold split
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

end Matching.Adversary.Colours

/-! Aggregate every test by composition at one fixed type. Each of
seven trials has a fixed list of possible supplies and a fixed observer. -/
namespace Matching.Adversary.Colours

open Trim
open Powers (fixes)

abbrev Host := (P ⇒ A) ⇒ A
abbrev Judge := P ⇒ A
abbrev Unknown := Host ⇒ Judge ⇒ A

variable {Γ : Ctx} {n : Nat}

def serial : Tm Γ (A ⇒ A ⇒ A) :=
  .lam (.lam (.lam (.app (.var (.vs (.vs .vz))) (.app (.var (.vs .vz)) (.var .vz)))))

def thenDo (s t : Tm Γ A) : Tm Γ A := .app (.app serial s) t

theorem respects {s t : Tm [] A} (h : Conv s t) : fixes s ↔ fixes t := by
  have p := Conv.app h (Conv.refl one)
  have q := Conv.app h (Conv.refl two)
  exact ⟨fun ⟨a,b⟩ => ⟨p.symm.trans a,q.symm.trans b⟩,fun ⟨a,b⟩ => ⟨p.trans a,q.trans b⟩⟩

theorem serial_test (s t : Tm [] A) : fixes (thenDo s t) ↔ fixes s ∧ fixes t := by
  rw [← Powers.factors_fix]
  have p (x : Tm [] C) : Conv (.app (thenDo s t) x) (.app s (.app t x)) := by
    apply by_eval
    intro e
    rfl
  exact ⟨fun ⟨a,b⟩ => ⟨(p _).symm.trans a,(p _).symm.trans b⟩,
    fun ⟨a,b⟩ => ⟨(p _).trans a,(p _).trans b⟩⟩

def add : Tm Γ (P ⇒ Host ⇒ Host) :=
  .lam (.lam (.lam (thenDo (.app (.var .vz) (.var (.vs (.vs .vz))))
    (.app (.var (.vs .vz)) (.var .vz)))))

def fan : List Mask → Tm [] Host
  | [] => .lam I
  | m :: ms => .app (.app add (code m)) (fan ms)

theorem fan_test (ms : List Mask) (k : Tm [] Judge) :
    fixes (.app (fan ms) k) ↔ ∀ m ∈ ms, fixes (.app k (code m)) := by
  induction ms with
  | nil =>
    refine ⟨fun _ _ h => (nomatch h),fun _ => ?_⟩
    exact ⟨by apply by_eval; intro e; rfl,by apply by_eval; intro e; rfl⟩
  | cons m ms ih =>
    have e : Conv (.app (fan (m :: ms)) k) (thenDo (.app k (code m)) (.app (fan ms) k)) := by
      apply by_eval
      intro e
      rfl
    rw [respects e,serial_test,ih,List.forall_mem_cons]

def checkPair : Tm Γ (Judge ⇒ Judge ⇒ Judge ⇒ Judge) :=
  .lam (.lam (.lam (.lam
    (.app Powers.mult (Powers.join
      (.app (.app (.var (.vs (.vs (.vs .vz)))) (.var .vz)) one)
      (.app (.app (.var (.vs (.vs .vz))) (.var .vz))
        (.app (.app (.var (.vs .vz)) (.var .vz)) two)))))))

def check (c : Hue) : Tm Γ Judge :=
  .app (.app (.app checkPair (project (fun _ => true))) (project (singleM c))) (project (others c))

theorem check_apply (a b c : Tm [] Judge) (v : Tm [] P) (z : Tm [] C) :
    Conv (.app (.app (.app (.app (.app checkPair a) b) c) v) z)
      (Powers.join (Powers.join (.app (.app a v) one)
        (.app (.app b v) (.app (.app c v) two))) z) := by
  apply by_eval
  intro g
  simp only [eval,checkPair,Powers.join]
  rfl

theorem check_iff (v : Tm [] P) (c : Hue) :
    fixes (.app (check c) v) ↔ Conv (exclusive v c) one := by
  have e (z : Tm [] C) :
      Conv (.app (.app (check c) v) z) (Powers.join (exclusive v c) z) :=
    check_apply _ _ _ v z
  constructor
  · intro h
    exact ((Powers.join_one _ _).mp ((e _).symm.trans h.1)).1
  · intro h
    have w (z : Tm [] C) : Conv (.app (.app (check c) v) z) z := by
      apply (e _).trans
      apply (Conv.app (Conv.app (.refl _) h) (.refl _)).trans
      apply by_eval
      intro g
      rfl
    exact ⟨w _,w _⟩

structure Trial where
  masks : List Mask
  look : Tm [] Judge

def plainTest : Trial := ⟨(List.finRange 3).map singleM,project (fun _ => true)⟩
def sameTest (c : Hue) : Trial := ⟨[singleM c],project (singleM c)⟩
def groupedTest (c : Hue) : Trial := ⟨[singleM c,others c],check c⟩

def tests := plainTest :: (List.finRange 3).map sameTest ++ (List.finRange 3).map groupedTest

theorem count : tests.length = 7 := rfl

def meets (v : Tm (Scope n) P) (t : Trial) :=
  ∀ x : Profile n, (∀ i, x i ∈ t.masks) → fixes (.app t.look (value v x))

theorem plain_iff (v : Tm (Scope n) P) :
    meets v plainTest ↔ ∀ u, fixes (dia (value v (plain u))) := by
  constructor
  · intro h u
    exact h _ (fun i => List.mem_map.mpr ⟨_,List.mem_finRange (u i),rfl⟩)
  · intro h x p
    have q (i) : ∃ c, singleM c = x i := by
      obtain ⟨c,_,e⟩ := List.mem_map.mp (p i)
      exact ⟨_,e⟩
    let u (i) := Classical.choose (q i)
    have a : plain u = x := funext fun i => Classical.choose_spec (q i)
    rw [← a]
    exact h u

theorem same_iff (v : Tm (Scope n) P) (c : Hue) :
    meets v (sameTest c) ↔ fixes (arm (value v (plain (fun _ => c))) (singleM c)) := by
  constructor
  · exact fun h => h _ (fun _ => .head _)
  · intro h x p
    have eq : x = plain (fun _ => c) := funext fun i => List.mem_singleton.mp (p i)
    rw [eq]
    exact h

theorem grouped_iff (v : Tm (Scope n) P) (c : Hue) :
    meets v (groupedTest c) ↔ ∀ u, Conv (exclusive (value v (split c u)) c) one := by
  constructor
  · intro h u
    apply (check_iff _ _).mp
    apply h
    intro i
    unfold split
    split
    · exact .head _
    · exact .tail _ (.head _)
  · intro h x p
    have q (i) : ∃ b : Bool, (if b then singleM c else others c) = x i := by
      rcases List.mem_cons.mp (p i) with e|e
      · exact ⟨true,e.symm⟩
      · exact ⟨false,(List.mem_singleton.mp e).symm⟩
    let u (i) := Classical.choose (q i)
    have eq : split c u = x := funext fun i => Classical.choose_spec (q i)
    rw [← eq]
    exact (check_iff _ _).mpr (h _)

theorem checked_iff (v : Tm (Scope n) P) : (∀ t ∈ tests, meets v t) ↔ Checked v := by
  simp only [tests,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_map,
    List.mem_finRange,true_implies, and_assoc,plain_iff,same_iff,grouped_iff]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun h => ⟨h.ordinary,h.agrees,h.grouped⟩⟩

end Matching.Adversary.Colours
