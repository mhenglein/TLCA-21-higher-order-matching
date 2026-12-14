import RelayInk

/-! Evaluation with a separate assignment at each argument depth.
Ordinary evaluation is the special case of a constant assignment.
Both interpretations use the same syntax. -/
namespace Matching.Relay

abbrev Tape (X : Ty → Type) (Γ : Ctx) := ∀ {a}, Var Γ a → Nat → X a
abbrev Kit (X : Ty → Type) := ∀ a, Nat → X a

variable {X Y : Ty → Type} {Γ : Ctx} {a b : Ty}

def pushIn (e : Tape X Γ) (v : X a) : Tape X (a :: Γ)
  | _, .vz, _ => v
  | _, .vs j, d => e j d

def act {D : Nat → Type} (C : Constants D) :
    {Γ : Ctx} → {a : Ty} → Tape (Val D) Γ → Nat → Tm Γ a → Val D a
  | _, _, e, d, .var j => e j d
  | _, _, _, _, .con j => C _ j
  | _, _, e, d, .app f x => act C e d f (act C e (d+1) x)
  | _, _, e, d, .lam t => fun v => act C (pushIn e v) d t

theorem act_eval {D : Nat → Type} (C : Constants D) (t : Tm Γ a) (e : Assignment D Γ) (d : Nat) :
    act C (fun i _ => e i) d t = eval C e t := by
  induction t generalizing d with
  | var | con => rfl
  | app _ _ l r => rw [act,eval,l,r]
  | lam t ih =>
    rw [act,eval]
    funext v
    have q : @pushIn (Val D) _ _ (fun {_} i _ => e i) v =
        (fun _ i _ => extend v e i) := by funext _ i _; cases i <;> rfl
    simp only [q,ih]

abbrev Staff (Γ : Ctx) := Tape Point Γ
abbrev Deck (Γ : Ctx) := Tape Image Γ

def draw (C : Kit Point) (e : Staff Γ) (d : Nat) (t : Tm Γ a) : Point a :=
  ⟨act (fun b j => (C b j).1) (fun x n => (e x n).1) d t,
   act (fun b j => (C b j).2) (fun x n => (e x n).2) d t⟩

theorem draw_lam (C : Kit Point) (e : Staff Γ) (d : Nat) (t : Tm (a :: Γ) b) (v : Point a) :
    applyAt (draw C e d (.lam t)) v = draw C (pushIn e v) d t := by
  have q : @pushIn V Γ a (fun {_} x n => (e x n).1) v.1 =
      (fun _ x n => (pushIn e v x n).1) := by funext _ i _; cases i <;> rfl
  have u : @pushIn Obj Γ a (fun {_} x n => (e x n).2) v.2 =
      (fun _ x n => (pushIn e v x n).2) := by funext _ i _; cases i <;> rfl
  simp only [draw,applyAt,act,q,u]

def on (C : Kit Image) (p : Paint) : Kit Point := fun a j => C a j p
def atInk (e : Deck Γ) (p : Paint) : Staff Γ := fun x n => e x n p
def run (C : Kit Image) (e : Deck Γ) (d : Nat) (t : Tm Γ a) : Image a :=
  fun p => draw (on C p) (atInk e p) d t

theorem run_lam (C : Kit Image) (e : Deck Γ) (d : Nat) (t : Tm (a :: Γ) b) (w : Image a) :
    use (run C e d (.lam t)) w = run C (pushIn e w) d t := by
  funext p
  have h : @atInk _ (pushIn e w) p = @pushIn Point _ a (atInk e p) (w p) := by
    funext _ i _; cases i <;> rfl
  simp only [run,use,draw_lam,h]

def paint (f : Image a) (s : Paint) : Image a := fun p => f (p ∘ s)

theorem paint_run (C : Kit Image) (e : Deck Γ) (d : Nat) (t : Tm Γ a) (s : Paint) :
    paint (run C e d t) s = run (fun b j => paint (C b j) s) (fun i k => paint (e i k) s) d t :=
  rfl

end Matching.Relay
