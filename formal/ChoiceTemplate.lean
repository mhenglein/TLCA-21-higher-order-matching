import ChoiceStatic

/-! A term on ground holes and fixed rigid names either selects
one hole for every filling or always prints a fixed outer head.
There is no restriction on its internal types. -/
namespace Matching.Choice

variable {I : Type} {Γ : Ctx} {a : Ty} {i : Nat}

inductive Name (I : Type) : Ty → Type
  | hole {i : Nat} (j : I) : Name I (.atom i)
  | fixed {a : Ty} (s : Spine) : Name I a

abbrev Names (I : Type) (Γ : Ctx) := ∀ {a}, Var Γ a → Name I a

def value (x : I → Spine) : {a : Ty} → Name I a → Obj a
  | _, .hole j => x j
  | a, .fixed s => (bridge a).up s

def assign (e : Names I Γ) (x : I → Spine) : Assignment Tree Γ := fun j => value x (e j)

def Selects (C : (I → Spine) → Spine) := ∃ i, ∀ x, C x = x i

def Static (C : (I → Spine) → Spine) :=
  Selects C ∨ ∀ n, ∃ k, ∀ x, root (C x n) = k

def Shared (e : Names I Γ) (t : Tm Γ a) :=
  ∀ n, ∃ k, ∀ x, Each (fun s => root (s n) = k) a (eval rigid (assign e x) t)

theorem header (t : Tm Γ a) (h : Head t) (e : Names I Γ) :
    Shared e t ∨ (∃ i, a = .atom i) ∧
      ∃ j, ∀ x, eval rigid (assign e x) t = constant (x j) a := by
  induction t with
  | var k =>
    cases z : e k with
    | hole j =>
      right
      exact ⟨⟨_,rfl⟩,j,fun x => by simp only [eval,assign,z,value]; rfl⟩
    | fixed s =>
      left
      intro n
      refine ⟨root (s n),?_⟩
      simp only [eval,assign,z,value]
      exact fun _ => from_name _ _ _
  | con j => exact .inl (fun n => ⟨.con j,fun _ => from_name _ (fun _ => .con j) n⟩)
  | lam => cases h
  | app f u ih _ =>
    cases h with
    | app h _ =>
      rcases ih h e with q | ⟨⟨_,z⟩,_⟩
      · left
        intro n
        obtain ⟨k,g⟩ := q n
        exact ⟨k,fun x => g x (eval rigid (assign e x) u)⟩
      · cases z

theorem template (e : Names I Γ) (t : Tm Γ (.atom i)) :
    Static (fun x => eval rigid (assign e x) t) := by
  have q (x) := (Exposure.correct t).1.semantic rigid (assign e x)
  simp only [q]
  have l := (Exposure.correct t).2
  generalize Exposure.normal t = w at l ⊢
  cases l with
  | base h =>
    rcases header w h e with p | ⟨_,b⟩
    · exact .inr p
    · exact .inl b

def bundle (C : (I → Spine) → Spine) : (a : Ty) → (I → Obj a) → Obj a
  | .atom _, x => C x
  | .arr _ b, fs => fun u => bundle C b (fun i => fs i u)

theorem pick {C : (I → Spine) → Spine} {i : I} (e : ∀ x, C x = x i)
    (a : Ty) (v : I → Obj a) : bundle C a v = v i := by
  induction a with
  | atom => exact e v
  | arr _ _ _ ih => funext u; exact ih (fun j => v j u)

theorem same_head {C : (I → Spine) → Spine} {n : Nat} {k : Code}
    (h : ∀ x, root (C x n) = k) (a : Ty) (v : I → Obj a) :
    Each (fun s => root (s n) = k) a (bundle C a v) := by
  induction a with
  | atom => exact h v
  | arr _ _ _ ih => exact fun u => ih (fun j => v j u)

end Matching.Choice
