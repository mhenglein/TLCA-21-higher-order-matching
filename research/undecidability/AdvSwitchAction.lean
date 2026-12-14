import AdvSwitchCompare

/-! An active switch recomputes p id at the current endpoint.
An inactive one uses the original endpoint. The extra test doubles
the result of the active action. -/
namespace Matching.Adversary.Switch

open Trim
open Powers (Model Tape offset offset_add dark nil)

variable {J : Type} {Γ : Ctx} {a : Ty}

def E : Tm Γ A :=
  .lam (.lam (.app (.var (.vs .vz)) (.lam (.app (.var (.vs .vz))
    (.app (.app (.var (.vs (.vs .vz))) (.lam (.var .vz))) (.var .vz))))))

def D : Tm Γ A :=
  .lam (.lam (.lam
    (let t := Tm.app (.app E (.var (.vs (.vs .vz)))) (.var (.vs .vz))
     .app t (.app t (.var .vz)))))

def action (j : J) : Run J → Tm Γ A
  | none => D
  | some v => if v j then E else N

def full (p : Model C) (f : Model U) : Model U :=
  p (fun y => f (p id y))

def short (p : Model C) (f : Model U) : Model U :=
  fun x => p (fun _ => f (p id x)) x

def toggle (j : J) (v w : Col J U) : Col J U
  | none, e, x => w boost e (w boost e x)
  | some s, e, x => if s j then w (some s) e x else v (some s) e x

theorem toggle_shift (j : J) {v w : Col J U} (a : Moves v) (b : Moves w)
    (m : ∀ s x y, v s blank (some 0) = some x → w s blank (some 0) = some y → x ≤ y)
    (z : ∀ s, v s blank (some 0) = some 0 → w s blank (some 0) = some 0) :
    Good U (toggle j v w) := by
  obtain ⟨c,l,h⟩ := a
  obtain ⟨d,k,g⟩ := b
  have a (s) : v s blank (some 0) = some (c s) := by erw [h]; rfl
  have b (s) : w s blank (some 0) = some (d s) := by erw [g]; rfl
  have le := fun s => m s _ _ (a s) (b s)
  have p (s) (e : c s = 0) : d s = 0 :=
    Option.some.inj ((b s).symm.trans (z s ((a s).trans (congrArg some e))))
  have eq : toggle j v w = fun s _ => offset (choose j c d s) := by
    funext s e x
    cases s with
    | none => change w boost e (w boost e x) = _; erw [g,offset_add]; rfl
    | some s => cases y : s j <;> simp [toggle,choose,h,g,y] <;> rfl
  rw [eq]
  exact (shifts (l.toggle j k le p)).good

theorem toggle_same (j : J) {v : Col J U} (h : Safe v) : Good U (toggle j v v) := by
  rcases unary h with ⟨w,_,p⟩|a
  · have e : toggle j v v = v := by
      funext s t x
      cases s with
      | none => exact (p boost t _).trans (p boost t _).symm
      | some s => simp [toggle]
    rw [e]
    exact h.good
  · exact toggle_shift j a a (fun _ _ _ i k =>
      Nat.le_of_eq (Option.some.inj (i.symm.trans k))) (fun _ h => h)

theorem closed (t : Tm [] a) : Safe (J := J) (fun _ _ => eval dark nil t) :=
  safe_term t (fun _ _ => nil) (fun i => nomatch i)

theorem is_shift {p : Col J C} {f : Col J U}
    (hp : Safe p) (x : Moves (fun s e => p s e id)) (y : Moves f)
    (l : Safe (a := U) (fun s e => short (p s e) (f s e)))
    (k : Safe (a := U) (fun s e => full (p s e) (f s e))) (j : J) :
    Good U (toggle j (fun s e => short (p s e) (f s e)) (fun s e => full (p s e) (f s e))) := by
  obtain ⟨d,_,g⟩ := x
  obtain ⟨m,_,w⟩ := y
  have a (s) : short (p s blank) (f s blank) (some 0) =
      p s blank (fun _ => some (m s + d s)) (some 0) := by
    unfold short
    dsimp only at g
    erw [w,g,zero_eval]
    rfl
  have b (s) : full (p s blank) (f s blank) = p s blank (offset (m s + d s)) := by
    unfold full
    congr 1
    funext t
    dsimp only at g
    erw [w,g,offset_add]
  have d0 (s) : p s blank id (some 0) = some (d s) := by
    dsimp only at g
    erw [g]; rfl
  have q := lit (hp.localRel lo blank live) (by erw [d0]; exact fun h => nomatch h) (m lo + d lo)
  have u := moving l (by dsimp only; erw [a]; exact q.2)
  have v := moving k (by dsimp only; erw [b]; exact q.1)
  apply toggle_shift j u v
  · intro s x y c r
    dsimp only at c r
    erw [a] at c
    erw [b] at r
    exact less (hp.localRel s blank smaller) c r
  · intro s c
    dsimp only at c ⊢
    erw [a] at c
    erw [b]
    exact stays (hp.localRel s blank positive) (d0 s) c

theorem handle (j : J) {p : Col J C} {f : Col J U} (hp : Safe p) (hf : Safe f) :
    Good U (toggle j (fun s e => short (p s e) (f s e)) (fun s e => full (p s e) (f s e))) := by
  have l : Safe (a := U) (fun s e => short (p s e) (f s e)) := ((closed N).ap hp).ap hf
  have k : Safe (a := U) (fun s e => full (p s e) (f s e)) := ((closed E).ap hp).ap hf
  have i : Safe (a := U) (J := J) (fun _ _ => id) := closed (.lam (.var .vz))
  rcases unary (hp.ap i) with ⟨_,_,a⟩|x
  · have eq : (fun s e => short (p s e) (f s e)) = (fun s e => full (p s e) (f s e)) := by
      funext s e y
      unfold short full
      congr 2
      funext z
      dsimp only at a
      erw [a,a]
    rw [eq]
    exact toggle_same _ k
  rcases unary hf with ⟨_,_,a⟩|y
  · have eq : (fun s e => short (p s e) (f s e)) = (fun s e => full (p s e) (f s e)) := by
      funext s e y
      unfold short full
      congr 2
      funext z
      erw [a,a]
    rw [eq]
    exact toggle_same _ k
  exact is_shift hp x y l k j

theorem action_safe (j : J) : Safe (fun s _ => eval dark nil (action j s)) := by
  refine ⟨fun s _ r => related_term r _ _ _ (fun i => nomatch i),?_⟩
  intro _ p r h ρ f u v
  have a := handle j ((Safe.mk r h).rename ρ) (Safe.mk u v)
  have eq : (fun s e => eval dark nil (action j s) (p s (e ∘ ρ)) (f s e)) =
      toggle j (fun s e => short (p s (e ∘ ρ)) (f s e))
        (fun s e => full (p s (e ∘ ρ)) (f s e)) := by
    funext s e y
    cases s with
    | none => rfl
    | some s => cases g : s j <;> simp only [action,toggle,g,if_false,if_true,
        Bool.false_eq_true] <;> rfl
  rw [eq]
  exact a

end Matching.Adversary.Switch
