import ChoiceExpose

/-! A test which returns arbitrary constant inputs really does
obtain its result by applying the input. Consequently it preserves
any predicate shared by every possible result of that input. -/
namespace Matching.Choice

def Each (P : Spine → Prop) : (a : Ty) → Obj a → Prop
  | .atom _, x => P x
  | .arr _ b, f => ∀ x, Each P b (f x)

def root : Code → Code
  | .app _ f _ => root f
  | t => t

variable {A a : Ty} {i : Nat} {Γ : Ctx} {t : Tm Γ a}

theorem from_name (a : Ty) (s : Spine) (n : Nat) :
    Each (fun v => root (v n) = root (s n)) a ((bridge a).up s) := by
  induction a generalizing s with
  | atom => exact Eq.refl _
  | arr b c _ ih =>
    intro x
    exact ih (fun m => .app b (s m) ((bridge b).down x m))

def First (e : Frame A Γ) (t : Tm Γ a) :=
  ∀ x P, Each P A x → Each P a (eval rigid (data e x) t)

def Other (e : Frame A Γ) (t : Tm Γ a) (n : Nat) :=
  ∃ k, ∀ x, Each (fun v => root (v n) = k) a (eval rigid (data e x) t)

theorem first_or_other (t : Tm Γ a) (h : Head t) (e : Frame A Γ) (n : Nat) :
    First e t ∨ Other e t n := by
  induction t with
  | var j =>
    cases z : e j with
    | ask => left; simp only [First,eval,data,z,val]; exact fun _ _ h => h
    | name s =>
      right; refine ⟨root (s n),?_⟩
      simp only [eval,data,z,val]
      exact fun _ => from_name _ _ _
  | con j => exact .inr ⟨.con j,fun _ => from_name _ (fun _ => .con j) _⟩
  | lam => cases h
  | app f u ih _ =>
    cases h with
    | app h _ =>
      rcases ih h e with q | ⟨k,g⟩
      · exact .inl (fun x P z => q x P z (eval rigid (data e x) u))
      · exact .inr ⟨k,fun x => g x (eval rigid (data e x) u)⟩

theorem open_test (e : Frame A Γ) (t : Tm Γ (.atom i)) (n : Nat)
    (p : Open (⟨e,t,n⟩ : Row A)) (x : Obj A) (P : Spine → Prop) (h : Each P A x) :
    P (eval rigid (data e x) t) := by
  have l := (Exposure.correct t).2
  rw [(Exposure.correct t).1.semantic]
  generalize r : Exposure.normal t = u at l ⊢
  cases l with
  | base k =>
    rcases first_or_other u k e n with q | ⟨j,q⟩
    · exact q x P h
    have same (s : Spine) : root (s n) = j := by
      rw [← p.2 s,Row.read,← read_normal,r]
      exact q _
    cases (same (fun _ => .var 0)).trans (same (fun _ => .con 0)).symm

theorem Open.test {r : Row A} (p : Open r) (x : Obj A)
    (P : Code → Prop) (h : Each (fun s => P (s r.level)) A x) : P (r.read x) := by
  cases r with | @mk Γ b e t n =>
    obtain ⟨j,m,_⟩ := p.1
    change b = .atom j at m
    subst b
    exact open_test e t n p x _ h

theorem rigid_drop {r : Row A} (v : Open r) {p : Map a A} {k : Code}
    (h : ∀ z, Each (fun s => root (s r.level) = k) A (p.act z)) :
    ¬Open (r.change p) := by
  intro y
  have eq (c : Code) : root c = k := by
    have w := v.test _ (fun c => root c = k) (h (constant (fun _ => c) a))
    rw [← Row.after,y.2] at w
    exact w
  cases (eq (.var 0)).trans (eq (.con 0)).symm

end Matching.Choice
