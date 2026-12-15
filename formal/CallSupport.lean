import Permissions

/-! A bound on the permissions of a successful answer at arbitrary order.
    A tag names one syntax occurrence across every copy of an answer.
    Permission to use input syntax passes down the argument edges of
    the long left side. Giving control back to an answer does not
    restrict its own calls to older arguments. -/

namespace Matching.Permissions
open Visibility

abbrev Env (Γ : Ctx) := ∀ {a}, Var Γ a → Bool → Value a
def add {Γ : Ctx} {a : Ty} (x : Bool → Value a) (e : Env Γ) : Env (a :: Γ)
  | _, .vz => x
  | _, .vs i => e i

def step (b : Bool) (z : Tag) : Tag := (z.1,b :: z.2)

def depth : Code → Nat
  | .app _ f t => max (depth f) (depth t + 1)
  | .lam t => depth t
  | _ => 0

variable {a b : Ty} {Γ : Ctx} {j k d : Nat} {g : Gate}

def answer (j : Nat) (m : Mask) : {Γ : Ctx} → {a : Ty} →
    Env Γ → Tag → Tm Γ a → Value a
  | _, _, e, z, .var x => e x (m z)
  | _, a, _, z, .con i => allow j a (m z) ((view j a).up (fun _ => .con i))
  | _, _, e, z, .app f t =>
    answer j m e (step false z) f (fun _ => answer j m e (step true z) t)
  | _, _, e, z, .lam t => fun x => answer j m (add x e) (step false z) t

def input (j : Nat) : {Γ : Ctx} → {a : Ty} → Env Γ → Bool → Tm Γ a → Value a
  | _, _, e, r, .var x => e x r
  | _, a, _, r, .con i => allow j a r ((view j a).up (fun _ => .con i))
  | _, _, e, r, .app f t => input j e r f (fun u => input j e (r && u) t)
  | _, _, e, r, .lam t => fun x => input j (add x e) r t

def Aligned (j k : Nat) (p : Bool) (e : Assignment Tree Γ) (w : Mask → Env Γ) :=
  ∀ {a} (x : Var Γ a) (g : Gate), Cost (quota k p) g →
    Good j k (!p) a (e x) (fun m => w m x (g m))

theorem answer_ok (ok : 1 ≤ k) (t : Tm Γ a) (z : Tag)
    (e : Assignment Tree Γ) (w : Mask → Env Γ) (r : Aligned j k true e w) :
    (Long t → Good j k true a (eval rigid e t) (fun m => answer j m (w m) z t)) ∧
    (Head t → Good j k false a (eval rigid e t) (fun m => answer j m (w m) z t)) := by
  induction t generalizing z with
  | var x =>
    have v := r x _ (one z)
    exact ⟨fun l => by cases l; exact v,fun _ => v⟩
  | @con Γ a i =>
    have v := (read_up j k ok a false).2 _ _ (fixed a i ((one z).more ok))
    exact ⟨fun l => by cases l; exact v,fun _ => v⟩
  | @app Γ a b f t lf lt =>
    have v : Head (.app f t) → Good j k false b (eval rigid e (.app f t))
        (fun m => answer j m (w m) z (.app f t)) := by
      intro h
      cases h with
      | app hf ht =>
        have f' := (lf (step false z) e w r).2 hf
        rw [Good] at f'
        exact f' (eval rigid e t) (fun m _ => answer j m (w m) (step true z) t)
          (fun _ _ => (lt (step true z) e w r).1 ht)
    exact ⟨fun l => by cases l with | base h => exact v h,v⟩
  | @lam a Γ b t ih =>
    refine ⟨?_,fun h => nomatch h⟩
    intro l
    cases l with
    | lam lt =>
      rw [Good]
      intro x y h
      refine (ih (step false z) (extend x e) (fun m => add (y m) (w m)) ?_).1 lt
      intro c i G cG
      cases i with
      | vz => exact h G cG
      | vs i => exact r i G cG

theorem input_ok (ok : 1 ≤ k) (t : Tm Γ a)
    (e : Assignment Tree Γ) (w : Mask → Env Γ) (r : Aligned j k false e w)
    (c : Cost d g) (l : d + depth (code t) ≤ k) :
    (Long t → Good j k false a (eval rigid e t) (fun m => input j (w m) (g m) t)) ∧
    (Head t → Good j k true a (eval rigid e t) (fun m => input j (w m) (g m) t)) := by
  induction t generalizing d g with
  | var x =>
    have v := r x _ (c.more (Nat.le_trans (Nat.le_add_right _ _) l))
    exact ⟨fun h => by cases h; exact v,fun _ => v⟩
  | @con Γ a i =>
    have v := (read_up j k ok a true).2 _ _ (fixed a i (c.more (Nat.le_trans (Nat.le_add_right _ _) l)))
    exact ⟨fun h => by cases h; exact v,fun _ => v⟩
  | @app Γ a b f t lf lt =>
    have v : Head (.app f t) → Good j k true b (eval rigid e (.app f t))
        (fun m => input j (w m) (g m) (.app f t)) := by
      intro h
      simp only [code,depth] at l
      cases h with
      | app hf ht =>
        have f' := (lf e w r c (by omega)).2 hf
        rw [Good] at f'
        exact f' (eval rigid e t) (fun m u => input j (w m) (g m && u) t)
          (fun u h => (lt e w r (c.and (h : Cost 1 u)) (by simp only [quota, ite_true]; omega)).1 ht)
    exact ⟨fun h => by cases h with | base hh => exact v hh,v⟩
  | @lam a Γ b t ih =>
    refine ⟨?_,fun h => nomatch h⟩
    intro h
    cases h with
    | lam lt =>
      rw [Good]
      intro x y h
      refine (ih (extend x e) (fun m => add (y m) (w m)) ?_ c l).1 lt
      intro c' i G cG
      cases i with
      | vz => exact h G cG
      | vs i => exact r i G cG

def closed : Env [] := fun x => nomatch x

def assign (j : Nat) (σ : Sub Γ []) (m : Mask) : Env Γ :=
  fun x _ => answer j m closed (x.level,[]) (σ x)

def run (j : Nat) (v : Tm Γ a) (σ : Sub Γ []) (m : Mask) :=
  (view j a).down (input j (assign j σ m) true v) 0

def cost (v : Code) := max 1 (depth v)

/-- The list works for all masks simultaneously, including the one
    turning off every call outside the list. The output can only lose
    subtrees, and a missing listed permission leaves a marker. -/
theorem controlled (j : Nat) (v : Tm Γ a) (l : Long v)
    (σ : Sub Γ []) (q : ∀ {b} (x : Var Γ b), Long (σ x)) :
    ∃ xs : List Tag, xs.length ≤ cost (code v) * heads (nf (sub σ v)) ∧
      Tracks j xs (nf (sub σ v)) (run j v σ) := by
  let e : Assignment Tree Γ := fun x => eval rigid reflectVars (σ x)
  have ok : 1 ≤ cost (code v) := Nat.le_max_left _ _
  have r : Aligned j (cost (code v)) false e (assign j σ) := by
    intro b x _ _
    exact (answer_ok (j := j) ok (σ x) (x.level,[]) reflectVars (fun _ => closed)
      (by intro _ i; cases i)).1 (q x)
  have z := (input_ok ok v e (assign j σ) r (free 0)
    (by rw [Nat.zero_add]; exact Nat.le_max_right _ _)).1 l
  have s := (read_up j _ ok _ false).1 _ _ z 0
  rw [nf,eval_sub]
  exact s

end Matching.Permissions
