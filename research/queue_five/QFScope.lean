import QFPaths

/-! # Remove tags belonging to skipped and local binders

Name the active tags by natural numbers from zero. An erased
binding is represented by none. Names are only assigned on entry.
-/

namespace Matching.Adversary.Five

variable {M E A F T Z : Type}

def mark (p : U A) : B A := fun x _ => p x
def paint (ρ : T → Option Nat) (p : Nat → U Nat) : T → B Nat :=
  fun t => mark ((ρ t).elim (constU 3) p)

def erase (ρ : T → Option Nat) := Sum.elim (fun _ : Bool => none) ρ

def grow (ρ : T → Option Nat) (n : Nat) (g : Bool) : Bool ⊕ T → Option Nat
  | .inl false => some n
  | .inl true => if g then none else some (n+1)
  | .inr t => ρ t

def width (g : Bool) := if g then 1 else 2

def Bounded (ρ : T → Option Nat) (n : Nat) :=
  ∀ t i, ρ t = some i → i < n

theorem grow_bound {ρ : T → Option Nat} {n : Nat} (h : Bounded ρ n) (g : Bool) :
    Bounded (grow ρ n g) (n + width g) := by
  rintro (b|t) i hi
  · cases b <;> cases g <;> simp [grow,width] at hi ⊢ <;> omega
  · have a := h t i hi
    cases g <;> simp [width] <;> omega

theorem erase_bound {ρ : T → Option Nat} {n : Nat} (h : Bounded ρ n) :
    Bounded (erase ρ) n := by
  rintro (b|t) i hi
  · cases hi
  · exact h t i hi

def Shield (o : Ops M E Nat) :=
  ∀ m u v k, ∃ f, o.move m u v k = k f (black 3)

theorem shield_enters {o : Ops M E Nat} (h : Shield o) : Enters o := by
  intro m u v k
  obtain ⟨f,g⟩ := h m u v k
  exact ⟨f,_,g⟩

def newTags (g : Bool) (p q : U Nat) : Tags Nat
  | false => mark p
  | true => if g then mark (constU 3) else mark q

def scopeOps (E : Type) (get : M → Bool) : Ops M E Nat where
  bad := 3
  stop := fun _ u v => u .a (v 1 3)
  move := fun m u v k =>
    k (set 3 .a (constU (u .a
      (checks false (get m) v (k (set 3 .a id) (newTags (get m) id id)))))) (black 3)

theorem scope_shield (get : M → Bool) : Shield (scopeOps E get) :=
  fun _ _ _ _ => ⟨_,rfl⟩

inductive Uses :
    {X Y W : Type} → (Y → Option Nat) → Node M E X Y W → W → List Nat → Prop where
  | point {X Y W : Type} {ρ : Y → Option Nat} {z : W} : Uses (X := X) ρ (.point z) z []
  | tag {X Y W : Type} {ρ : Y → Option Nat} {z : W} {t : Y} {l r : Node M E X Y W}
      {n : Nat} {w : List Nat} (atName : ρ t = some n) (tail : Uses ρ l z w) :
      Uses ρ (.tag t l r) z (n :: w)
  | move {X Y W : Type} {ρ : Y → Option Nat} {z : W}
      {m : M} {u : Slot → Node M E X Y (Option W)}
      {v : Bool → Node M E X Y (Bool ⊕ W)} {k : Node M E (Option X) (Bool ⊕ Y) W}
      {w : List Nat} (tail : Uses (erase ρ) k z w) : Uses ρ (.move m u v k) z w

theorem paint_erase (ρ : T → Option Nat) (p : Nat → U Nat) :
    paint (erase ρ) p = Sum.elim (black 3) (paint ρ p) := by
  funext t
  cases t <;> rfl

theorem paint_grow (ρ : T → Option Nat) (n : Nat) (g : Bool) (p : Nat → U Nat) :
    paint (grow ρ n g) p =
      Sum.elim (newTags g (p n) (p (n+1))) (paint ρ p) := by
  funext t
  rcases t with (b|t)
  · cases b <;> cases g <;> rfl
  · rfl

variable {ρ : T → Option Nat} {y : Z} {w : List Nat} {t : Node M E F T Z}

theorem uses_word (h : Uses ρ t y w) {o : Ops M E Nat} (ok : Shield o)
    (f : F → Frame Nat) (p : Nat → U Nat) (z : Z → Nat) :
    run o f (paint ρ p) z t = applyWord p w (z y) := by
  induction h with
  | point => rfl
  | tag a _ ih =>
    simp only [run,paint,mark,a,Option.elim,apply_cons]
    exact congrArg _ (ih f z)
  | @move X Y W r _ m u v k _ _ ih =>
      rw [run]
      obtain ⟨d,b⟩ := ok m (fun i x => run o f (paint r p) (push x z) (u i))
        (fun j l e => run o f (paint r p) (two l e z) (v j))
        (fun a q => run o (push a f) (Sum.elim q (paint r p)) z k)
      rw [b,← paint_erase]
      exact ih _ _

theorem uses_bound {n : Nat} (h : Uses ρ t y w) (e : Bounded ρ n) :
    ∀ i ∈ w, i < n := by
  induction h with
  | point => simp
  | tag b _ ih =>
    intro i a
    rcases List.mem_cons.mp a with rfl|l
    · exact e _ _ b
    · exact ih e i l
  | move _ ih => exact ih (erase_bound e)

theorem empty_uses {x : Z} (h : Uses ρ t y []) (r : Goes true t x) : y = x := by
  generalize e : ([] : List Nat) = s at h
  induction h with
  | point => cases r; rfl
  | tag => cases e
  | move _ ih => cases r with
    | move g => exact ih g e

def neutral (ρ : T → Option Nat) := paint ρ (fun _ => id)

theorem scope_trail (get : M → Bool) (h : Goes false t y) (ρ : T → Option Nat) :
    (∃ w, Uses ρ t y w) ∨
    (∀ p z, run (scopeOps E get) p (neutral ρ) z t = 3) := by
  induction h with
  | point => exact .inl ⟨[],.point⟩
  | @tag X Y W z b l r a ih =>
    cases eb : ρ b with
    | none =>
      right
      intro p y
      simp [run,neutral,paint,eb,mark,constU]
    | some n =>
      rcases ih ρ with ⟨w,h⟩|bad
      · exact .inl ⟨n::w,.tag eb h⟩
      · right
        intro p a
        rw [run]
        have eq : neutral ρ b = proj false := by
          simp [neutral,paint,eb]
          rfl
        rw [eq]
        exact bad p a
  | move _ ih =>
    rcases ih (erase ρ) with ⟨w,h⟩|bad
    · exact .inl ⟨w,.move h⟩
    · right
      intro p z
      rw [run]
      simp only [neutral,paint_erase] at bad
      exact bad _ _

def Reads (ρ : T → Option Nat) (v : Ref M E F T) (w : List Nat) :=
  Uses ρ v (.inl false) w ∧ w ≠ []

def refScope (get : M → Bool) (p : F → Frame Nat) (ρ : T → Option Nat)
    (v : Ref M E F T) := atRef (scopeOps E get) p (neutral ρ) v

theorem read_word {v : Ref M E F T} (h : Reads ρ v w)
    {o : Ops M E Nat} (ok : Shield o) (f : F → Frame Nat) (p : Nat → U Nat) (l r) :
    atRef o f (paint ρ p) v l r = applyWord p w l :=
  uses_word h.1 ok f p (two l r void)

theorem read_scope {v : Ref M E F T} (h : Reads ρ v w)
    (get : M → Bool) (p : F → Frame Nat) (x : Nat) :
    refScope get p ρ v x 3 = x := by
  have e := read_word h (scope_shield get) p (fun _ => id) x 3
  have g : applyWord (fun _ => id) w x = x := by
    clear h e
    induction w with
    | nil => rfl
    | cons f w ih => exact ih
  exact e.trans g

theorem ref_scope (get : M → Bool) (ρ : T → Option Nat) (v : Ref M E F T)
    (h : ∀ s, Goes s v (.inl s)) :
    (∃ w, Reads ρ v w) ∨ (∀ p x, refScope get p ρ v x 3 = 3) := by
  rcases scope_trail get (h false) ρ with ⟨w,d⟩|bad
  · left
    refine ⟨w,d,?_⟩
    rintro rfl
    cases empty_uses d (h true)
  · exact .inr (fun p x => bad p (two x 3 void))

def Maps (ρ : T → Option Nat) (g : Bool) (v : Bool → Ref M E F T)
    (l r : List Nat) :=
  Reads ρ (v false) l ∧ (if g then Reads ρ (v true) r else r = [])

def evalRefs (get : M → Bool) (p : F → Frame Nat) (ρ : T → Option Nat)
    (v : Bool → Ref M E F T) : Tags Nat := fun i => refScope get p ρ (v i)

theorem refs_scope (get : M → Bool) (ρ : T → Option Nat) (g : Bool)
    (v : Bool → Ref M E F T) (h : ∀ s, watched s g v) :
    (∃ l r, Maps ρ g v l r ∧
      ∀ p x, checks false g (evalRefs get p ρ v) x = x) ∨
    (∀ p x, checks false g (evalRefs get p ρ v) x = 3) := by
  rcases ref_scope get ρ (v false) (fun s => (h s).1) with ⟨l,h₁⟩|b
  · cases g with
    | false => exact .inl ⟨l,[],⟨h₁,rfl⟩,fun p x => read_scope h₁ get p x⟩
    | true =>
      rcases ref_scope get ρ (v true) (fun s => (h s).2 rfl) with ⟨r,h₂⟩|b
      · refine .inl ⟨l,r,⟨h₁,h₂⟩,?_⟩
        intro p x
        exact (read_scope h₁ get p _).trans (read_scope h₂ get p x)
      · exact .inr (fun p x => (read_scope h₁ get p _).trans (b p x))
  · right
    intro p x
    exact b p _

end Matching.Adversary.Five
