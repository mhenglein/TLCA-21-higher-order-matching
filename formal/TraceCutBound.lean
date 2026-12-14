import TraceCutOrder

/-! Conversely two labels suffice to detect a split. The list
of trials may be empty. -/
namespace Matching.TraceCut

variable {Γ : Ctx} {i n : Nat} {ps : List (Trial Γ)}

def extendKey {a : Ty} {Δ : Ctx} (x : Key i Γ a)
    (d : ∀ {b}, Var Δ b → Key i Γ b) : ∀ {b}, Var (a :: Δ) b → Key i Γ b
  | _, .vz => x
  | _, .vs j => d j

def tagPair (i : Nat) : ∀ {b}, Var (Unary i :: Unary i :: Γ) b → Key i Γ b :=
  extendKey (.tag 0) (extendKey (.tag 1) (fun x => .ordinary x))

def feed (i : Nat) : Sub (Pair Γ i) (Unary i :: Unary i :: Γ) :=
  push (.app (.var .vz) (.con 0)) (push (.app (.var (.vs .vz)) (.con 0))
    (fun x => .var (.vs (.vs x))))

def two (g : Gate Γ i) : Marked Γ i := ⟨tagPair i,sub (feed i) g⟩

theorem singleton {g : Gate Γ i} {p : Trial Γ} {b : Bool} (h : Takes g p b) :
    visits p (two g) = [picked b 0 1] := by
  let f := fun w : List Nat => decide (w = [picked b 0 1])
  have z : f [] = false := rfl
  have e : f (visits p (two g)) = true := by
    refine Eq.trans (Eq.symm ?_) h
    unfold visits two
    dsimp only
    rw [eval_sub]
    apply scan z g (fun x => eval mute (fun x => read p (tagPair i x)) (feed i x))
      (Cellular.raw (lamp p i b))
    intro _ j
    cases j with
    | vz => cases b <;> rfl
    | vs j =>
      cases j with
      | vz => cases b <;> rfl
      | vs j =>
        exact scan z (p.give j) silent (Cellular.raw dark) (fun _ => quiet_zero z _)
  exact of_decide_eq_true e

theorem of_ordered (v : Ordered i ps) : United i ps := by
  rintro g m h ⟨⟨p,a,e⟩,q,b,d⟩
  obtain ⟨r,u,t⟩ := v (by intro w; subst ps; cases a) (two g)
  have small (s : Trial Γ) (l : s ∈ ps) : picked (m r) 0 1 = picked (m s) 0 1 := by
    obtain ⟨w,k⟩ := t s l
    rw [singleton (h r u),singleton (h s l)] at k
    exact (List.cons.inj k).1
  have eq := (small p a).symm.trans (small q b)
  rw [e,d] at eq
  cases eq

theorem characterize : United i ps ↔ Ordered i ps := ⟨ordered,of_ordered⟩

theorem joint (l : limit Γ i ≤ n) (f : Trial Γ → Spine → Prop) :
    Works i n ps f ↔ ∀ qs, qs.Sublist ps → Ordered i qs → Works i n qs f := by
  simp only [sublists (ps := ps) l, characterize]

theorem realize (l : limit Γ i ≤ n) (t : Tm Γ (.atom i)) :
    (∃ u : Tm Γ (.atom i), Fits n u ∧ ∀ p ∈ ps, Conv (sub p.give u) (sub p.give t)) ↔
      ∀ qs, qs.Sublist ps → Ordered i qs →
        ∃ u : Tm Γ (.atom i), Fits n u ∧ ∀ p ∈ qs, Conv (sub p.give u) (sub p.give t) := by
  have z := joint (ps := ps) l (fun p s => s p.ctx.length = p.see t p.ctx.length)
  simpa only [Works,conv_iff,Trial.normal] using z

end Matching.TraceCut
