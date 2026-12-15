import FixedWordEdge

/-! # Combining tests for the single closed child

J is λh. h (λx. x). A callback may occur arbitrarily often in a
proposed solution. It cannot forge the ground variable that the
child of J must return. This yields a product test even when both
factors contain arbitrary rigid symbols. -/
namespace Matching.Fixed.Functional.Child

open Adversary
open Adversary.Powers (Counts Model dark nil black)
open Scan (O D One)

abbrev H : Ty := D ⇒ Scan.O
abbrev P : Ty := H ⇒ Scan.O
abbrev J : Tm [] P := selfArg
abbrev V := Option Nat
abbrev green : V := some 0
abbrev pin : V := some 1

variable {Γ Δ : Ctx} {S T : Ty}

def read (f : V → V) : V := if f pin = pin then green else none

def Hides (k : Model H) : Prop := ∀ f, k f ≠ pin
def Detects (k : Model H) : Prop := ∀ f, k f = green → ∃ z, f z = pin

theorem read_hides : Hides read := by
  intro f
  unfold read
  split <;> intro e <;> cases e

theorem read_detects : Detects read := by
  intro f e
  unfold read at e
  split at e
  · exact ⟨pin,by assumption⟩
  · cases e

def Avoids (y : V) : (a : Ty) → Model a → Prop
  | .atom _, v => v ≠ y
  | .arr _ b, f => ∀ z, Avoids y b (f z)

theorem blank {y : V} (e : none ≠ y) (a : Ty) : Avoids y a (black a) := by
  induction a with
  | atom => exact e
  | arr _ _ _ ih => exact fun _ => ih

inductive Here (Γ : Ctx) : {a : Ty} → Tm (O :: Γ) a → Prop
  | top : Here Γ (.var .vz)

theorem inner_head {a : Ty} (t : Tm (O :: Γ) a) (l : Head t) {e : Assignment Counts Γ}
    (h : ∀ {b} (j : Var Γ b), Avoids pin b (e j)) (v : V) :
    Here Γ t ∨ Avoids pin a (eval dark (extend (a := Scan.O) (D := Counts) v e) t) := by
  cases l with
  | var i =>
    cases i with
    | vz => exact .inl .top
    | vs i => exact .inr (h i)
  | con => exact .inr (blank (by intro z; cases z) _)
  | @app _ _ _ f x p _ =>
    rcases inner_head f p h v with r|r
    · cases r
    · exact .inr (r _)
termination_by sizeOf t

theorem return_pin (t : Tm Γ D) {e : Assignment Counts Γ}
    (h : ∀ {b} (j : Var Γ b), Avoids pin b (e j)) (v : V)
    (p : eval dark e t v = pin) : Conv t (.lam (.var .vz)) := by
  obtain ⟨s,m,l,_⟩ := normal_exists t
  rw [m.semantic dark] at p
  cases l with
  | @lam _ _ _ b d =>
    cases d with
    | base a =>
      rcases inner_head b a h v with r|r
      · cases r; exact m
      · exact False.elim (r p)

theorem recognize (t : Tm [] P) {k : Model H} (h : Hides k) (a : Detects k)
    (p : eval dark nil t k = green) : Conv t J := by
  obtain ⟨u,c⟩ := Marker.head_call (j := 0) (T := D) t k p
  erw [c.semantic dark] at p
  obtain ⟨z,e⟩ := a _ p
  refine c.trans (.lam (.app (.refl _) (return_pin u ?_ z e)))
  intro b j
  cases j with
  | vz => exact h
  | vs j => cases j

theorem test (t : Tm [] P) : eval dark nil t read = green ↔ Conv t J :=
  ⟨recognize t read_hides read_detects,fun h => by rw [h.semantic dark]; rfl⟩


/-- A closed term either fails or calls its sole argument. -/
theorem range (t : Tm [] P) (k : Model H) :
    eval dark nil t k = none ∨ ∃ f, eval dark nil t k = k f := by
  obtain ⟨w,m,l,_⟩ := normal_exists t
  rw [m.semantic dark]
  cases l with
  | @lam _ _ _ v p =>
    cases p with
    | base p =>
      rcases Marker.classify (j := 0) (T := D) v p with dead | hit
      · exact .inl (dead _)
      · cases hit with
        | use u => exact .inr ⟨eval dark (extend k nil) u,rfl⟩

def combine : Tm [] (P ⇒ P ⇒ P) :=
  .lam (.lam (.lam
    (.app (.var (.vs (.vs .vz))) (.lam
      (.app (.var (.vs (.vs .vz))) (.lam
        (.app (.var (.vs (.vs .vz))) (.lam
          (.app (.var (.vs (.vs .vz))) (.app (.var (.vs .vz)) (.var .vz)))))))))))

theorem pure_combine : Uses [] combine := by
  simp [combine,Uses,P,H,D,Scan.One,Scan.O]

def product (t u : Tm Γ P) : Tm Γ P := .app (.app (sub empty combine) t) u

theorem product_sub (t u : Tm Γ P) (σ : Sub Γ Δ) :
    sub σ (product t u) = product (sub σ t) (sub σ u) := by
  rw [product,sub,sub,sub_sub]
  have e : (fun {a} (i : Var [] a) => sub σ (empty i)) = @empty Δ := empty_unique _ _
  rw [e]; rfl

theorem pure_product {t u : Tm Γ P} (p : Uses [] t) (q : Uses [] u) :
    Uses [] (product t u) := ⟨⟨uses_weaken pure_combine,p⟩,q⟩

def withRight (u : Tm [] P) : Model H :=
  fun f => eval dark nil u (fun g => read (fun x => f (g x)))

theorem hidden (u : Tm [] P) : Hides (withRight u) := by
  intro f
  unfold withRight
  rcases range u (fun g => read (fun x => f (g x))) with h|⟨g,h⟩
  · intro e; exact (by cases h.symm.trans e)
  · rw [h]
    exact read_hides _

theorem detected (u : Tm [] P) : Detects (withRight u) := by
  intro f p
  unfold withRight at p
  rcases range u (fun g => read (fun x => f (g x))) with h|⟨g,h⟩
  · cases h.symm.trans p
  · obtain ⟨x,e⟩ := read_detects _ (h.symm.trans p)
    exact ⟨g x,e⟩

/-- T and U face exactly the same substitution. A repeated call
inside either of their children cannot return the required pin. -/
theorem product_iff (t u : Tm [] P) :
    Conv (product t u) J ↔ Conv t J ∧ Conv u J := by
  have b : eval dark nil (product t u) read = eval dark nil t (withRight u) := by
    rw [product,eval,eval,Marker.closed dark nil combine nil]
    rfl
  rw [← test (product t u),b]
  constructor
  · intro p
    have a := recognize t (hidden u) (detected u) p
    rw [a.semantic dark] at p
    exact ⟨a,(test _).mp p⟩
  · rintro ⟨a,c⟩
    rw [a.semantic dark]
    exact (test _).mpr c


/- A row may use one additional ground variable b. With h : H the test
demands h I in the open context b, h. Replace b by h (λ_. h I). -/
abbrev Row := Scan.O ⇒ P
def goal : Tm [] Row := .lam (.lam (.app (.var .vz) (.lam (.var .vz))))
def kill : Tm [] (Row ⇒ P) :=
  .lam (.lam (.app (.app (.var (.vs .vz))
    (.app (.var .vz) (.lam (.app (.var (.vs .vz)) (.lam (.var .vz)))))) (.var .vz)))

def base : Assignment Counts [H,O] :=
  extend (D := Counts) (a := H) read (extend (a := Scan.O) (D := Counts) none nil)

inductive Root : {a : Ty} → Tm [H,O] a → Prop
  | name : Root (.var .vz)
  | call (x : Tm [H,O] D) : Root (.app (.var .vz) x)

theorem root_head {a : Ty} (v : Tm [H,O] a) (l : Head v) :
    Root v ∨ eval dark base v = black a := by
  cases l with
  | var i =>
    cases i with
    | vz => exact .inl .name
    | vs i =>
      cases i with
      | vz => exact .inr rfl
      | vs i => cases i
  | con => exact .inr rfl
  | @app _ _ _ f t p _ =>
    rcases root_head f p with h|h
    · cases h
      exact .inl (.call t)
    · exact .inr (congrFun h _)
termination_by sizeOf v

theorem open_test (v : Tm [H,O] O) (l : Head v) (p : eval dark base v = green) :
    Conv v (.app (.var .vz) (.lam (.var .vz))) := by
  rcases root_head v l with h|h
  · cases h with
    | call u =>
      obtain ⟨x,k⟩ := read_detects (eval dark base u) p
      refine .app (.refl _) (return_pin u ?_ x k)
      intro _ j
      cases j with
      | vz => exact read_hides
      | vs j =>
        cases j with
        | vz => exact fun e => nomatch e
        | vs j => cases j
  · cases h.symm.trans p

theorem row_test (t : Tm [] Row) :
    eval dark nil t none read = green ↔ Conv t goal := by
  constructor
  · intro p
    obtain ⟨u,c,l,_⟩ := normal_exists t
    rw [c.semantic dark] at p
    cases l with
    | lam l =>
      cases l with
      | lam l =>
        cases l with
        | base h => exact c.trans (.lam (.lam (open_test _ h p)))
  · intro p
    rw [p.semantic dark]
    rfl

def erase (t : Tm Γ Row) : Tm Γ P := .app (sub empty kill) t

theorem erase_iff (t : Tm Γ Row) (σ : Sub Γ []) :
    Conv (sub σ (erase t)) J ↔ Conv (sub σ t) goal := by
  rw [erase,sub,weaken_close,← test,← row_test]
  rfl

def pack (xs : List (Tm Γ Row)) : Tm Γ P :=
  xs.foldr (fun v z => product (erase v) z) (sub empty J)

theorem pack_iff (xs : List (Tm Γ Row)) (σ : Sub Γ []) :
    Conv (sub σ (pack xs)) J ↔ ∀ t ∈ xs, Conv (sub σ t) goal := by
  induction xs with
  | nil =>
    change Conv (sub σ (sub empty J)) J ↔ _
    rw [weaken_close]
    exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),fun _ => .refl _⟩
  | cons v w ih =>
    change Conv (sub σ (product (erase v) (pack w))) J ↔ _
    rw [product_sub,product_iff,erase_iff,ih,List.forall_mem_cons]

theorem pack_pure (xs : List (Tm Γ Row)) (p : ∀ t ∈ xs, Uses [] t) :
    Uses [] (pack xs) := by
  induction xs with
  | nil => exact uses_weaken (by simp [J,selfArg,H,P,Uses,Scan.One,D,Scan.O])
  | cons v w ih =>
    have a : Uses [] kill := by simp [kill,Row,H,P,Uses,Scan.One,D,Scan.O]
    exact pure_product ⟨uses_weaken a,p v List.mem_cons_self⟩
      (ih (fun t h => p t (List.mem_cons_of_mem _ h)))

end Matching.Fixed.Functional.Child
