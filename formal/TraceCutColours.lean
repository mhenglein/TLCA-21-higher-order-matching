import TraceCutFactor

/-! Reading a variable several times need not use the same trial
each time. Independent choices preserve the common prefix. -/
namespace Matching.TraceCut

open Cellular (Env evalD run)

variable {Γ : Ctx} {i j : Nat} {ps : List (Trial Γ)} {S : Nat → Bool}

abbrev Reads (t : Marked Γ i) := ∀ {a}, Var t.ctx a → Trial Γ

def vary (t : Marked Γ i) (r : Reads t) : List Nat :=
  eval mute (fun x => read (r x) (t.key x)) t.body

def lightKeys (t : Marked Γ i) (S : Nat → Bool) (j : Nat) (r : Reads t) : Env t.ctx :=
  fun x => evalD (step S j (t.key x)) (lamp (r x) i true)

theorem key_value (t : Marked Γ i) (S : Nat → Bool) (j : Nat) (r : Reads t) :
    run t.body (lightKeys t S j r) = checkFirst S j true (vary t r) :=
  scan (f := checkFirst S j true) rfl t.body
    (fun x => read (r x) (t.key x)) (Cellular.raw (lightKeys t S j r))
    (fun x => scan_key (r x) (t.key x))

theorem at_tag (p q : Trial Γ) (k : Nat) :
    evalD (step S j (.tag (i := i) k)) (lamp p i true) =
    evalD (step S j (.tag (i := i) k)) (lamp q i true) := by
  apply Subtype.ext
  rw [step]
  split
  · split <;> rfl
  · rfl

def Drawn (ps : List (Trial Γ)) (t : Marked Γ i) (r : Reads t) :=
  ∀ {a} (x : Var t.ctx a), r x ∈ ps

theorem key_mix {t : Marked Γ i} {r : Reads t} (z : Drawn ps t r) :
    Mixed ps (fun p => lightKeys t S j (fun _ => p)) (lightKeys t S j r) := by
  intro _ x
  dsimp only [lightKeys]
  cases e : t.key x with
  | ordinary y => exact .inr ⟨y,r x,z x,rfl,fun _ _ => rfl⟩
  | tag k => exact .inl fun _ _ => at_tag _ _ _

theorem first_mixed (v : ps ≠ []) (h : Ordered i ps) {t : Marked Γ i}
    (y : ∀ p ∈ ps, (visits p t).find? S = some j) {r : Reads t} (z : Drawn ps t r) :
    (vary t r).find? S = some j := by
  have all (p) (m : p ∈ ps) : run t.body (lightKeys t S j (fun _ => p)) = true := by
    rw [key_value]
    change checkFirst S j true (visits p t) = true
    simp [checkFirst,y p m]
  have q := independent v |>.mp h t.body _ _ (key_mix z) all
  rw [key_value] at q
  unfold checkFirst at q
  cases e : (vary t r).find? S with
  | none => rw [e] at q; cases q
  | some k =>
    rw [e] at q
    exact congrArg some (eq_of_beq (eq_of_beq q))

theorem robust (v : ps ≠ []) (h : Ordered i ps) (t : Marked Γ i) :
    ∃ p ∈ ps, ∀ r : Reads t, Drawn ps t r →
      (visits p t).eraseDups <+: (vary t r).eraseDups := by
  obtain ⟨p,m,q⟩ := earliest (of_ordered h) v t
  refine ⟨p,m,?_⟩
  intro r d
  exact initial _ _ (fun S j y => first_mixed v h (fun a w => q a w S j y) d)

end Matching.TraceCut
