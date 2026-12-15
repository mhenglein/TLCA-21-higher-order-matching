import Numbered
import Minimal

/-! A cut reduces the head count at a nonleaf. To cover leaves too,
    break ties by counting nonzero constants, variables and applications. -/
namespace Matching.Tally
open Visibility

def FreeSpare (w : Price) := ∀ i, w (.atom i,some 0) = 0
def FreeLeaves (w : Price) := ∀ i name, w (.atom i,name) = 0

def extra : Code → Nat
  | .var _ => 1
  | .con i => if i = 0 then 0 else 1
  | .lam t => extra t
  | .app _ f t => extra f + extra t + 1

def Saves (w : Price) (j d k : Nat) (x y : Code) :=
  heads y ≤ heads x ∧ extra y ≤ extra x ∧
  (d ≤ j → j < d + k → extra y < extra x ∧ (FreeLeaves w → heads y < heads x))

variable {Γ Δ : Ctx} {a b : Ty} {w : Price}
  {j d k m : Nat} {x y f g : Code}

theorem empty (w : Price) (j d : Nat) (c : Code) : Saves w j d 0 c c := by
  unfold Saves
  omega

theorem join (a : Ty) (h : Saves w j d k f g) (e : Saves w j (d+k) m x y) :
    Saves w j d (k+m) (.app a f x) (.app a g y) := by
  obtain ⟨fh,fe,fs⟩ := h
  obtain ⟨xh,xe,xs⟩ := e
  simp only [Saves,heads,extra]
  refine ⟨by omega,by omega,?_⟩
  intro lo hi
  by_cases low : j < d+k
  · obtain ⟨s,t⟩ := fs lo low
    exact ⟨by omega,fun p => by have z := t p; omega⟩
  · obtain ⟨s,t⟩ := xs (by omega) (by omega)
    exact ⟨by omega,fun p => by have z := t p; omega⟩

theorem positive (c : Code) : 1 ≤ heads c := by
  have z := AtomPath.head_count c 0
  omega

theorem cheaper {i : Nat} {r : Roles Γ} {t : Tm Γ (.atom i)}
    (free : FreeSpare w) (h : Head t) (z : 0 < charge w r t) :
    extra (.con 0) < extra (code t) ∧ (FreeLeaves w → heads (.con 0) < heads (code t)) := by
  cases h with
  | var x =>
    refine ⟨Nat.zero_lt_succ _,fun e => ?_⟩
    simp [charge,code,label,e i none] at z
  | con n =>
    refine ⟨?_,fun e => ?_⟩
    · have hn : n ≠ 0 := by
        rintro rfl
        simp [charge,code,label,free i] at z
      simp [code,extra,hn]
    · simp [charge,code,label,e i (some n)] at z
  | app hf' ht' =>
    rename_i f t
    have hf := positive (code f)
    have ht := positive (code t)
    simp only [code,extra,heads,ite_true]
    omega

theorem full {i : Nat} {r : Roles Γ} {t u : Tm Γ (.atom i)}
    (free : FreeSpare w) (h : Head t) (g : Head u) (z : Saves w j d k (code t) (code u)) :
    let v := (replace (some j) (d+k) (charge w r t) u).1
    Long v ∧ Saves w j d (k + charge w r t) (code t) (code v) := by
  simp only [replace,hit,decide_eq_true_eq]
  split
  · next atRoot =>
      have reduce := cheaper free h (r := r) (by omega)
      exact ⟨.base (.con _),positive _,Nat.le_of_lt reduce.1,fun _ _ => reduce⟩
  · next outside =>
      exact ⟨.base g,z.1,z.2.1,fun lo hi => z.2.2 lo (by omega)⟩

theorem cut_saves (free : FreeSpare w) (t : Tm Γ a) (r : Roles Γ) (q : Bool) (d j : Nat) :
    (Long t → Long (cut w (some j) r q d t).1 ∧
      Saves w j d (count w r q t) (code t) (code (cut w (some j) r q d t).1)) ∧
    (Head t → Head (cut w (some j) r false d t).2 ∧
      Saves w j d (below w r false t) (code t) (code (cut w (some j) r false d t).2)) := by
  induction t generalizing q d with
  | var x =>
    constructor
    · intro l; cases l
      exact full (r := r) free (.var x) (.var x) (empty _ _ _ _)
    · exact fun h => ⟨h,empty _ _ _ _⟩
  | @con Γ a n =>
    constructor
    · intro l; cases l
      rename_i i _
      exact full (i := i) (r := r) free (.con n) (.con n) (empty _ _ _ _)
    · exact fun h => ⟨h,empty _ _ _ _⟩
  | @app Γ a b f t ihf iht =>
    let u := Tm.app (cut w (some j) r false d f).2
      (cut w (some j) r (fixed r f) (d + below w r false f) t).1
    have z : Head (.app f t) → Head u ∧
        Saves w j d (below w r false (.app f t)) (code (.app f t)) (code u) := by
      intro h
      cases h with
      | app hf ht =>
        obtain ⟨g,s⟩ := (ihf r false d).2 hf
        obtain ⟨v,p⟩ := (iht r (fixed r f) (d + below w r false f)).1 ht
        exact ⟨.app g v,join a s p⟩
    refine ⟨?_,z⟩
    intro l
    cases l with
    | base h => exact full (r := r) free h (z h).1 (z h).2
  | lam t ih =>
    constructor
    · intro l
      cases l with
      | lam ht =>
        obtain ⟨v,p⟩ := (ih (more r q) q d).1 ht
        simp only [count,below,charge,fixed,Bool.false_eq_true,ite_false,Nat.add_zero]
        exact ⟨.lam v,p⟩
    · intro h; cases h

theorem ren_extra (ρ : Ren Γ Δ) (v : Tm Γ a) : extra (code (ren ρ v)) = extra (code v) := by
  induction v generalizing Δ <;> simp_all only [extra,ren,code]

theorem ren_saves (ρ : Ren Γ Δ) {t u : Tm Γ a} (z : Saves w j d k (code t) (code u)) :
    Saves w j d k (code (ren ρ t)) (code (ren ρ u)) := by
  unfold Saves
  rw [ren_extra,ren_extra,(AtomPath.same_profile _ _ 0).1,(AtomPath.same_profile _ _ 0).1]
  exact z

end Matching.Tally
