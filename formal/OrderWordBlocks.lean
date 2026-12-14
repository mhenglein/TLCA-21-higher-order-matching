import OrderWord

/-! The two leaf tests are common to both orders. They force every
decoded letter to be a pure block. -/
namespace Matching.OrderWord

variable {Γ Δ : Ctx} {I : Type}

def bottom : Tm [] D := .lam (.con 1)
def top : Tm [] D := .lam (.app (.con 2) (.con 1 : Tm [O] O))
def Simple (x : Tm [] D) := x = idTm ∨ x = mark ∨ x = bottom ∨ x = top
def Legal (x : I → Tm [] D) := ∀ i, Simple (x i)

def Holds (p q : (I → Tm [] D) → Tm [] O → Tm [] O) :=
  ∀ x, Legal x → ∀ z, (z = leaf ∨ z = goal) → ∀ c, (c = leaf ∨ c = goal) → Conv (p x z) c → Conv (q x z) c

def read (l : List I) (x : I → Tm [] D) (z : Tm [] O) := run x l z

def rebuilt (h : Unary Γ) (s : Letter Γ → Tm Γ D) (l : List (Letter Γ))
    (x : Letter Γ → Tm [] D) (z : Tm [] O) := run (fun i => sub (given h x) (s i)) l z

theorem unchanged (l : List I) (z : Tm [] O) : Conv (run (fun _ => idTm) l z) z := by
  induction l with
  | nil => exact .refl _
  | cons i l ih => exact (Conv.beta _ _).trans ih

theorem each_changes (l : List I) (f : I → Tm [] D) (a b : Tm [] O)
    (p : eval bits nilEnv (run f l a) ≠ eval bits nilEnv (run f l b)) :
    ∀ i ∈ l, ∃ x y : Bool, eval bits nilEnv (f i) x ≠ eval bits nilEnv (f i) y := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [run,eval] at p
    intro j m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,_,p⟩
    · exact ih (fun e => p (congrArg _ e)) j m

theorem blocks {h : Unary Γ} {s : Letter Γ → Tm Γ D} {l : List (Letter Γ)}
    (all : ∀ i, i ∈ l) (p : Holds (read l) (rebuilt h s l)) :
    ∃ B : Letter Γ → List (Letter Γ), ∀ i, Conv (s i) (block (B i)) := by
  let f := fun i => sub (given h (fun _ => idTm)) (s i)
  have e : eval bits nilEnv (run f l leaf) ≠ eval bits nilEnv (run f l goal) := by
    have x := (p (fun _ => idTm) (fun _ => .inl rfl) leaf (.inl rfl) leaf (.inl rfl) (unchanged l leaf)).semantic bits nilEnv
    have y := (p (fun _ => idTm) (fun _ => .inl rfl) goal (.inr rfl) goal (.inr rfl) (unchanged l goal)).semantic bits nilEnv
    exact fun k => Bool.false_ne_true (x.symm.trans (k.trans y))
  have z (i : Letter Γ) : ∃ w, Conv (s i) (block w) := by
    obtain ⟨x,y,ne⟩ := each_changes l f leaf goal e i (all i)
    unfold f at ne
    rw [eval_sub] at ne
    exact word_of_change h (s i) (x := x) (y := y) ne
  exact ⟨fun i => Classical.choose (z i),fun i => Classical.choose_spec (z i)⟩

theorem append (l r : List I) (x : I → Tm [] D) (z : Tm [] O) :
    run x (l ++ r) z = run x l (run x r z) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,run,ih]

theorem read_block (h : Unary Γ) (w : List (Letter Γ))
    (x : Letter Γ → Tm [] D) (z : Tm [] O) :
    Conv (.app (sub (given h x) (block w)) z) (run x w z) := by
  let t := run (fun i : Letter Γ => Tm.var (.vs (b := O) i)) w (.var .vz)
  suffices sub (single z) (sub (slift (given h x)) t) = run x w z by
    exact (Conv.beta (sub (slift (given h x)) t) z).trans (this ▸ Conv.refl _)
  unfold t
  induction w with
  | nil => rfl
  | cons i l ih =>
    simp only [run,sub,slift,ih]
    rw [sub_ren]
    exact congrArg (fun f => Tm.app f _) (sub_id (x i))

theorem flatten {h : Unary Γ} {s : Letter Γ → Tm Γ D} (l : List (Letter Γ))
    {B : Letter Γ → List (Letter Γ)} (p : ∀ i, Conv (s i) (block (B i)))
    (x : Letter Γ → Tm [] D) (z : Tm [] O) :
    Conv (rebuilt h s l x z) (run x (l.flatMap B) z) := by
  induction l with
  | nil => exact .refl _
  | cons i l ih =>
    rw [List.flatMap_cons,append]
    exact (Conv.app ((p i).subst (given h x)) ih).trans (read_block h _ _ _)

end Matching.OrderWord
