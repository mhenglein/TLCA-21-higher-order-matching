import CallbackWash

namespace Matching.Callback

abbrev Row (m : Nat) := Fin m → Query
abbrev Word (m : Nat) := List (Fin m)

def Full (i d : Nat) (r : Row m) := ∀ j, Real (K i) d (r j)
def FreshRow (i : Nat) (r : Row m) := ∀ j, Cold (K i) (r j)

def comp (f g : Unary) : Unary :=
  ⟨fun x => f.1 (g.1 x),fun s x => f.2 s (g.2 s x)⟩

def chain (r : Row m) : Word m → Unary
  | [] => identity
  | j :: w => comp (context (r j)) (chain r w)

def along (r : Row m) (w : Word m) (x : Cell) := run (chain r w) x

def Open (d : Nat) (r : Row m) (w : Word m) := ∀ j ∈ w, Live d (context (r j))

variable {i d m : Nat} {f g : Unary} {r : Row m} {w a b : Word m} {j : Fin m}

theorem real_comp (p : Real (D i) d f) (q : Real (D i) d g) : Real (D i) d (comp f g) :=
  ⟨fun h v _ _ z => p.natural _ v _ _ (q.natural h v _ _ z),
    fun _ l _ u => (p.more l).apply ((q.more l).apply u)⟩

theorem cold_comp (p : Cold (D i) f) (q : Cold (D i) g) : Cold (D i) (comp f g) :=
  fun _ _ h => p _ _ (q _ _ h)

theorem Full.chain (h : Full i d r) (w : Word m) : Real (D i) d (Callback.chain r w) := by
  induction w with
  | nil => exact real_id _ _
  | cons _ _ ih => exact real_comp (context_real (h _)) ih

theorem FreshRow.chain (p : FreshRow i r) (w : Word m) : Cold (D i) (Callback.chain r w) := by
  induction w with
  | nil => exact cold_id _
  | cons _ _ ih => exact cold_comp (cold_context (p _)) ih

theorem cons (j : Fin m) (w : Word m) (r : Row m) (x : Cell) :
    along r (j :: w) x = run (context (r j)) (along r w x) := rfl

theorem along_append (a b : Word m) (r : Row m) (x : Cell) :
    along r (a ++ b) x = along r a (along r b x) := by
  induction a with
  | nil => rfl
  | cons j a ih => rw [List.cons_append,cons,cons,ih]

theorem chain_append (a b : Word m) (r : Row m) :
    chain r (a ++ b) = comp (chain r a) (chain r b) :=
  eta_unary fun _ => along_append _ _ _ _

theorem empty_open (d : Nat) (r : Row m) : Open d r [] := by intro _ h; cases h

theorem open_cons : Open d r (j :: w) ↔ Live d (context (r j)) ∧ Open d r w := by
  rw [Open,List.forall_mem_cons]
  rfl

theorem open_append : Open d r (a ++ b) ↔ Open d r a ∧ Open d r b := by
  rw [Open,List.forall_mem_append]
  rfl

theorem stopped (h : Full i d r) (p : ¬Open d r w) (x y : Cell) :
    along r w x = along r w y := by
  induction w with
  | nil => exact False.elim (p (empty_open _ _))
  | cons j w ih =>
    rw [cons,cons]
    by_cases l : Live d (context (r j))
    · rw [ih (fun z => p (open_cons.mpr ⟨l,z⟩))]
    · rw [fixed_reset (context_real (h _)) (Nat.le_refl _) l]
      rfl

theorem stop_chain (h : Full i d r) (p : ¬Open d r w) (x : Cell) :
    chain r w = reset (along r w x) :=
  eta_unary fun _ => stopped h p _ _

end Matching.Callback
