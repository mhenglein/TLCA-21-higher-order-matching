import Terminal
import HeadLabels

/-! Symbolic tests for open terms. After choosing actual function arguments
    in the open model of one site, keep the ground arguments as fresh names.
    Conversion of the symbolic results permits any ground arguments in the
    test. Separately, preserve a terminal observation in any open context. -/
namespace Matching.Pieces

open Visibility Cellular

variable {Γ Δ : Ctx} {a b : Ty} {j k : Nat} {D : Nat → Type}

abbrev Fill (Γ : Ctx) := (i : Nat) → Nat → Tm Γ (.atom i)

def lift (p : Fill Γ) : Fill (a :: Γ) := fun i r => ren shift (p i r)

/-- A simultaneous replacement, including open terms under lambdas. -/
def plug : {Γ : Ctx} → Fill Γ → {a : Ty} → Tm Γ a → Tm Γ a
  | _, _, _, .var x => .var x
  | _, p, .atom i, .con r => p i r
  | _, _, .arr _ _, .con r => .con r
  | _, p, _, .app f s => .app (plug p f) (plug p s)
  | _, p, _, .lam t => .lam (plug (lift p) t)

def meaning (p : Fill Γ) (C : Constants D) (e : Assignment D Γ) : Constants D
  | .atom i, r => eval C e (p i r)
  | .arr a b, r => C (a ⇒ b) r

theorem under (p : Fill Γ) (C : Constants D) (e : Assignment D Γ) (x : Val D a) :
    meaning (lift p) C (extend x e) = meaning p C e := by
  funext b r
  cases b with
  | atom => rw [meaning,meaning,lift,eval_ren]; rfl
  | arr => rfl

theorem interpret (p : Fill Γ) (C : Constants D) (e : Assignment D Γ) (t : Tm Γ a) :
    eval C e (plug p t) = eval (meaning p C e) e t := by
  induction t with
  | var => rfl
  | @con _ a _ => cases a <;> rfl
  | app _ _ l r => rw [plug,eval,l,r]; rfl
  | lam _ h =>
    rw [plug,eval,eval]
    funext x
    rw [h,under]

theorem restore (p : Fill Γ) {u v : Tm Γ a} (h : Conv u v) :
    Conv (plug p u) (plug p v) := by
  apply conv_iff.mpr
  unfold nf
  rw [interpret,interpret,h.semantic]

theorem increases (p : Fill Γ) (t : Tm Γ a) :
    heads (code t) ≤ heads (code (plug p t)) := by
  induction t with
  | var => exact Nat.le_refl _
  | @con _ a _ =>
    cases a with
    | atom => exact Tally.positive _
    | arr => exact Nat.le_refl _
  | app _ _ l r => exact Nat.add_le_add (l p) (r p)
  | lam _ h => exact h (lift p)

theorem agree {p q : Fill Γ} {d : Tm Γ a}
    (h : ∀ i r, (Ty.atom i,r) ∈ symbols d → Conv (p i r) (q i r)) :
    Conv (plug p d) (plug q d) := by
  induction d with
  | var => exact .refl _
  | @con _ a r =>
    cases a with
    | atom i => exact h i r List.mem_cons_self
    | arr => exact .refl _
  | app _ _ l r =>
    exact .app (l fun i j m => h i j (List.mem_append_left _ m))
      (r fun i j m => h i j (List.mem_append_right _ m))
  | lam _ ih =>
    exact .lam (ih fun i r m => (h i r m).rename shift)

/-- Different child fillings need only agree at names surviving in the
    common symbolic output, even if either evaluation copies a child. -/
theorem surviving {p q : Fill Γ} {d t u : Tm Γ a}
    (l : Conv t d) (r : Conv u d)
    (h : ∀ i n, (Ty.atom i,n) ∈ symbols d → Conv (p i n) (q i n)) :
    Conv (plug p t) (plug q u) :=
  (restore p l).trans ((agree h).trans (restore q r).symm)

def NormalFill (p : Fill Γ) := ∀ i r, Long (p i r)

theorem lifted {p : Fill Γ} (h : NormalFill p) : NormalFill (lift (a := a) p) := by
  intro i r
  exact (Ground.ren_shape (p i r) shift
    (AtomPath.alphabet _ (symbols (p i r)) (fun _ u => u))).2.2.1 (h i r)

theorem shape {p : Fill Γ} (ok : NormalFill p) (t : Tm Γ a) :
    (Long t → Long (plug p t)) ∧ (Head t → ∀ u v, a = u ⇒ v → Head (plug p t)) := by
  induction t with
  | var =>
    exact ⟨by intro h; cases h; exact .base (.var _),fun _ _ _ _ => .var _⟩
  | @con _ a r =>
    cases a with
    | atom i => exact ⟨fun _ => ok i r,by intro _ _ _ h; cases h⟩
    | arr => exact ⟨(by intro h; cases h),fun _ _ _ _ => .con _⟩
  | lam _ ih =>
    exact ⟨by intro h; cases h with | lam w => exact .lam ((ih (lifted ok)).1 w),
      by intro h; cases h⟩
  | app f t l r =>
    have step : Head (.app f t) → Head (plug p (.app f t)) := by
      intro h
      cases h with
      | app m n => exact .app ((l ok).2 m _ _ rfl) ((r ok).1 n)
    exact ⟨by intro h; cases h with | base w => exact .base (step w),
      fun h _ _ _ => step h⟩

theorem head_bound {p : Fill Γ} (h : NormalFill p) (t : Tm Γ a) :
    heads (nf t) ≤ heads (nf (plug p t)) := by
  obtain ⟨v,c,l,z⟩ := normal_exists t
  rw [(restore p c).same_nf,(Tally.long_code _).1 ((shape h v).1 l),← z]
  exact increases p v


def Fresh (k : Nat) (t : Tm Γ a) := ∀ x ∈ symbols t, x.2 < k

def row (k : Nat) (e : Sub Γ Δ) : Sub Γ Δ
  | .atom _, x => .con (k + x.level)
  | .arr _ _, x => e x

/-- Restore constant k + level to the actual term at that variable. -/
def recover (k : Nat) : {Γ : Ctx} → Sub Γ Δ → Fill Δ
  | [], _, _, r => .con r
  | a :: Γ, g, i, r =>
    if h : a = .atom i ∧ k + Γ.length = r then h.1 ▸ (g .vz)
    else recover k (fun x => g (.vs x)) i r

theorem at_name (k : Nat) (g : Sub Γ Δ) (x : Var Γ (.atom j)) :
    recover k g j (k+x.level) = g x := by
  induction Γ with
  | nil => cases x
  | cons a Γ ih =>
    cases x with
    | vz => rw [recover,dite_eq_left ⟨rfl,rfl⟩]
    | vs x =>
      have ne : ¬ (a = .atom j ∧ k + Γ.length = k + x.level) :=
        fun h => Nat.ne_of_lt x.lt (Nat.add_left_cancel h.2).symm
      rw [Var.level,recover,dite_eq_right ne]
      exact ih (fun y => g (.vs y)) x

theorem before (g : Sub Γ Δ) {r : Nat} (l : r < k) :
    recover k g j r = .con r := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    have ne : ¬ (a = .atom j ∧ k + Γ.length = r) := by omega
    rw [recover,dite_eq_right ne]
    exact ih (fun y => g (.vs y))


theorem fixed (g : Sub Γ Δ) (C : Constants D) (f : Assignment D Δ)
    {Θ : Ctx} {t : Tm Θ a} (h : Fresh k t) (w : Assignment D Θ) :
    eval (meaning (recover k g) C f) w t = eval C w t := by
  induction t with
  | var => rfl
  | @con _ a r =>
    cases a with
    | atom => rw [eval,meaning,before g (show r < k from h _ List.mem_cons_self)]; rfl
    | arr => rfl
  | app _ _ l r =>
    rw [eval,eval,l (fun _ m => h _ (List.mem_append_left _ m)),
      r (fun _ m => h _ (List.mem_append_right _ m))]
  | lam _ ih =>
    rw [eval,eval]
    funext x
    exact ih h _

def Clean (k : Nat) (e : Sub Γ Δ) :=
  ∀ {a b} (x : Var Γ (a ⇒ b)), Fresh k (e x)

def SameFunctions (F : Frame) (e g : Sub Γ Δ) :=
  ∀ {a b} (x : Var Γ (a ⇒ b)), F.denote (e x) = F.denote (g x)

theorem reinstate {F : Frame} {e g : Sub Γ Δ} (c : Clean k e)
    (same : SameFunctions F e g) {s : Tm Γ a} (h : Fresh k s) :
    eval (meaning (recover k g) F.interp F.env) F.env (sub (row k e) s) =
      F.denote (sub g s) := by
  unfold Frame.denote
  rw [eval_sub,eval_sub,fixed g _ _ h]
  apply congrArg (fun w : Assignment F.Base Γ => eval F.interp w s)
  funext b x
  cases b with
  | atom => rw [row,eval,meaning,at_name]
  | arr => rw [row,fixed g _ _ (c x)]; exact same x

/-- Filling the names of the selected row with an actual test's ground
    arguments has the same success criterion as the entire test. -/
theorem filled {s : Tm Γ a} {t : Tm Δ a} {e g : Sub Γ Δ}
    (hs : Fresh k s) (c : Clean k e) (same : SameFunctions (frame t) e g) :
    Conv (plug (recover k g) (sub (row k e) s)) t ↔ Conv (sub g s) t := by
  rw [← separates,← separates t (sub g s)]
  have h := reinstate c same hs
  unfold Frame.denote at h ⊢
  rw [interpret,h]

theorem normal_recover {g : Sub Γ Δ} (l : ∀ {i} (x : Var Γ (.atom i)), Long (g x)) :
    NormalFill (recover k g) := by
  intro i r
  induction Γ with
  | nil => exact .base (.con _)
  | cons a Γ ih =>
    rw [recover]
    split
    · next h =>
      obtain ⟨rfl,_⟩ := h
      exact l .vz
    · exact ih (g := fun y => g (.vs y)) (fun z => l (.vs z))

theorem row_bound {s : Tm Γ a} {t : Tm Δ a} {e g : Sub Γ Δ}
    (hs : Fresh k s) (c : Clean k e) (same : SameFunctions (frame t) e g)
    (l : ∀ {i} (x : Var Γ (.atom i)), Long (g x)) (ok : Conv (sub g s) t) :
    heads (nf (sub (row k e) s)) ≤ heads (nf t) := by
  rw [← ((filled hs c same).mpr ok).same_nf]
  exact head_bound (normal_recover l) _


/-- Equality of a single symbolic row handles every tuple of actual
    arguments in its function class. No equality of ground tables is
    assumed, and no arbitrary table is required to be definable. -/
theorem transfer {s s' : Tm Γ a} {t : Tm Δ a} {e g : Sub Γ Δ}
    (hs : Fresh k s) (hs' : Fresh k s') (c : Clean k e)
    (same : SameFunctions (frame t) e g)
    (keep : nf (sub (row k e) s) = nf (sub (row k e) s'))
    (ok : Conv (sub g s) t) : Conv (sub g s') t := by
  have good := (filled hs c same).mpr ok
  exact (filled hs' c same).mp ((restore _ (conv_iff.mpr keep).symm).trans good)

/-- Insert a closed term at one distinguished variable of an open
    test. The variable can occur any number of times. -/
def test (t : Tm [] a) (w : Tm (a :: Γ) b) : Tm Γ b :=
  sub (single (sub empty t)) w

theorem tracks {t u : Tm [] a} (h : Improves t u) (w : Tm (a :: Γ) b) :
    Tracks (test t w) (test u w) := by
  apply better_term
  intro d x i c e f p
  cases x with
  | vs x => exact p x
  | vz =>
    change Le i a (value c (sub empty t) e) (value c (sub empty u) f)
    rw [value,value,eval_sub,eval_sub]
    have eq (y : Env Γ) :
        (fun {a} (v : Var [] a) => eval (paint c) (raw y) (@empty Γ a v)) = @raw [] nil := by
      funext _ z; cases z
    rw [eq,eq]
    exact h i c

theorem open_tests (t : Tm [] a) :
    ∃ u : Tm [] a, Long u ∧ Live.narrow (cap a) u = true ∧
    ∀ {Γ b} (w : Tm (a :: Γ) b), terminal (nf (test t w)) = true →
      nf (test t w) = nf (test u w) ∧
      ∀ p : Fill Γ, Conv (plug p (test t w)) (plug p (test u w)) := by
  obtain ⟨u,l,q,h⟩ := uniform t (Nat.le_refl _)
  refine ⟨u,l,q,?_⟩
  intro Γ b w r
  have result := observed _ _ (tracks h w) r
  exact ⟨result,fun p => restore p (conv_iff.mpr result)⟩

end Matching.Pieces
