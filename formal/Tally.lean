import Layer

/-! Track a full typed head, distinguishing each constant from variables
of that type. The contribution of a neutral spine is paid only when the
spine reaches its result atom. Lambdas do not contribute. -/
namespace Matching.Tally
open Visibility

abbrev Label := Ty × Option Nat
abbrev Price := Label → Nat

def label : Ty → Code → Label
  | a, .var _ => (a, none)
  | a, .con i => (a, some i)
  | b, .app a f _ => label (a ⇒ b) f
  | b, .lam t => label b t

def inside (w : Price) : Code → Nat
  | .con _ | .var _ => 0
  | .lam t => inside w t
  | .app a f t => inside w f + (inside w t + w (label (.atom a.result) t))

def total (w : Price) (a : Ty) (c : Code) :=
  inside w c + w (label (.atom a.result) c)

/-- The price of the original readback bounds how many different
    experiments can affect it. -/
def Limited (cost : Code → Nat) (s : Forest) := ∀ n, ∃ bad : List Nat,
    bad.length ≤ cost (s none n) ∧ ∀ k, k ∉ bad → s (some k) n = s none n

def Stable (w : Price) : (a : Ty) → Family a → Prop
  | .atom i, v => Limited (total w (.atom i)) v
  | .arr a b, f => ∀ x : Family a, Stable w a x → Stable w b (fun p => f p (x p))

def Readable (w : Price) (a : Ty) (v : Family a) :=
  Limited (total w a) (fun p => (bridge a).down (v p))

def Neutral (w : Price) (l : Label) (a : Ty) (v : Family a) :=
  ∃ s : Forest, Limited (inside w) s ∧
    (∀ n, label a (s none n) = l) ∧ ∀ p, v p = (bridge a).up (s p)

variable {Γ : Ctx} {a b : Ty} {v : Family a} {f : Family (a ⇒ b)}
  {w : Price} {l : Label}

theorem variable_head (w : Price) (a : Ty) (n : Nat) :
    Neutral w (a,none) a (fun _ => (bridge a).up (fun _ => .var n)) :=
  ⟨fun _ _ => .var n,fun _ => ⟨[],Nat.le_refl _,fun _ _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩

theorem const_head (w : Price) (a : Ty) (i : Nat) :
    Neutral w (a,some i) a (fun _ => rigid a i) :=
  ⟨fun _ _ => .con i,fun _ => ⟨[],Nat.le_refl _,fun _ _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩

theorem neutral_app (hf : Neutral w l (a ⇒ b) f) (hv : Readable w a v) :
    Neutral w l b (fun p => f p (v p)) := by
  obtain ⟨s,hs,name,e⟩ := hf
  refine ⟨fun p n => .app a (s p n) ((bridge a).down (v p) n),?_,name,?_⟩
  · intro n
    obtain ⟨xs,d,r⟩ := hs n
    obtain ⟨ys,d',r'⟩ := hv n
    simp only at d' r'
    refine ⟨xs ++ ys,?_,?_⟩
    · rw [List.length_append]
      exact Nat.add_le_add d d'
    · intro k hk
      dsimp only
      rw [r k (fun h => hk (List.mem_append_left _ h)),
          r' k (fun h => hk (List.mem_append_right _ h))]
  · intro p
    dsimp only
    rw [e]
    rfl

theorem read_reflect (w : Price) (a : Ty) :
    (∀ v : Family a, Stable w a v → Readable w a v) ∧
    (∀ (l : Label) (v : Family a), Neutral w l a v → Stable w a v) := by
  induction a with
  | atom i =>
    constructor
    · exact fun _ h => h
    · rintro _ v ⟨s,hs,_,e⟩
      rw [Stable]
      intro n
      obtain ⟨xs,d,r⟩ := hs n
      have eq : ∀ p, v p = s p := e
      refine ⟨xs,?_,?_⟩
      · rw [eq]
        exact Nat.le_trans d (Nat.le_add_right _ _)
      · intro k hk; rw [eq,eq,r k hk]
  | arr a b ha hb =>
    constructor
    · intro f hf n
      rw [Stable] at hf
      let x : Family a := fun _ => (bridge a).up (fun _ => .var n)
      obtain ⟨xs,d,r⟩ := hb.1 _ (hf x (ha.2 _ x (variable_head w a n))) (n+1)
      exact ⟨xs,d,fun k hk => congrArg Code.lam (r k hk)⟩
    · intro l f hf
      rw [Stable]
      exact fun x h => hb.2 l _ (neutral_app hf (ha.1 _ h))

theorem stable_term (t : Tm Γ a) (e : Envs Γ)
    (he : ∀ {b} (x : Var Γ b), Stable w b (fun p => e p x)) :
    Stable w a (Interpreted t e) := by
  induction t with
  | var x => exact he x
  | con i => exact (read_reflect w _).2 _ _ (const_head w _ i)
  | app f t ihf iht =>
    have z := ihf e he
    rw [Stable] at z
    exact z _ (iht e he)
  | lam t ih =>
    rw [Stable]
    intro x hx
    apply ih (fun p => extend (x p) (e p))
    intro b i
    cases i with
    | vz => exact hx
    | vs j => exact he j

def hit : Mode → Nat → Nat → Bool
  | none, _, _ => false
  | some j, d, k => decide (d ≤ j ∧ j < d+k)

theorem change {i : Nat} {u v : Family (.atom i)} (d : Nat)
    (h : Neutral w l (.atom i) u) (e : ∀ p, hit p d (w l) = false → v p = u p) :
    Stable w (.atom i) v := by
  obtain ⟨s,hs,name,q⟩ := h
  have eq : ∀ p, hit p d (w l) = false → v p = s p := fun p he => (e p he).trans (q p)
  rw [Stable]
  intro n
  obtain ⟨xs,b,r⟩ := hs n
  refine ⟨xs ++ List.range' d (w l),?_,?_⟩
  · rw [List.length_append,List.length_range',eq none rfl]
    change _ ≤ inside w (s none n) + w (label (.atom i) (s none n))
    rw [name]
    exact Nat.add_le_add_right b _
  · intro j hj
    have out : j ∉ List.range' d (w l) := fun h => hj (List.mem_append_right _ h)
    have ne : hit (some j) d (w l) = false := by
      simp only [hit,decide_eq_false_iff_not]
      rintro ⟨low,high⟩
      exact out (List.mem_range'.mpr ⟨j-d,by omega,by rw [Nat.one_mul]; omega⟩)
    rw [eq _ ne,eq none rfl,r j (fun z => hj (List.mem_append_left _ z))]

end Matching.Tally
