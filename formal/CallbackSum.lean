import CallbackLive

/-! A chain of callbacks, each supplied a single unary map.
The cost of a position is the number of applications it prints
when its map is constantly a new ground name. -/
namespace Matching.Callback

def line (q : Query) := ask q identity
def weight (d : Nat) (q : Query) := (body d (context q)).size
def sum (d : Nat) (r : Row m) (w : Word m) := (w.map (fun j => weight d (r j))).sum

variable {i d k m : Nat} {t x : Shape} {f : Unary} {q : Query} {r : Row m} {w a b : Word m}

theorem sum_cons (d : Nat) (r : Row m) (j : Fin m) (w : Word m) :
    sum d r (j :: w) = weight d (r j) + sum d r w := by simp [sum]

theorem sum_append (d : Nat) (r : Row m) (a b : Word m) :
    sum d r (a ++ b) = sum d r a + sum d r b := by simp [sum]

theorem sum_member {j : Fin m} (p : j ∈ w) : weight d (r j) ≤ sum d r w := by
  induction w with
  | nil => cases p
  | cons l w ih =>
    rw [sum_cons]
    rcases List.mem_cons.mp p with rfl | u
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih u) (Nat.le_add_left _ _)

theorem sum_lower (h : Full i d r) (p : Open d r w) (x : Cell) :
    sum d r w + x.1.size ≤ (along r w x).1.size := by
  induction w with
  | nil => simp [sum, along, chain, run, identity]
  | cons j w ih =>
    obtain ⟨l,s⟩ := open_cons.mp p
    rw [sum_cons,Nat.add_assoc,cons,run_at (context_real (h j)) (Nat.le_refl d)]
    exact Nat.le_trans (Nat.add_le_add_left (ih s) _) (Shape.plug_live l _)

theorem sum_body (h : Full i d r) (p : Open d r w) :
    sum d r w ≤ (body d (chain r w)).size := sum_lower h p (dot d)

theorem Shape.cut_cost (t : Shape) (k : Nat) :
    (Shape.run k (fun _ => .hole k) t).size ≤ (Shape.run k id t).size := by
  induction t with
  | name | hole => exact Nat.le_refl _
  | lam _ ih => exact ih
  | app _ _ _ ih iu => exact Nat.succ_le_succ (Nat.add_le_add ih iu)
  | mark _ _ ih =>
    rw [Shape.run,Shape.run]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ ih

theorem weight_line (h : Real (K i) d q) : weight d q ≤ (line q).1.size := by
  unfold weight line body
  rw [context_run,ask_at h (Nat.le_refl d),ask_at h (Nat.le_refl d)]
  exact Shape.cut_cost _ _

theorem Shape.act_lower (k : Nat) (t : Shape) (l : k ∈ x.holes) :
    (Shape.run k id t).size ≤ (Shape.act k k x t).size ∧
    (k ∈ t.labels → (Shape.run k id t).size + x.size ≤ (Shape.act k k x t).size) := by
  induction t with
  | name | hole => exact ⟨Nat.le_refl _,by intro h; cases h⟩
  | lam _ ih => exact ih
  | app _ v u ih iu =>
    refine ⟨Nat.succ_le_succ (Nat.add_le_add ih.1 iu.1),?_⟩
    intro e
    rw [Shape.run,Shape.size]
    change _ ≤ (Shape.act k k x v).size + (Shape.act k k x u).size + 1
    rcases List.mem_append.mp e with u | u
    · have := ih.2 u; have := iu.1; omega
    · have := iu.2 u; have := ih.1; omega
  | mark j t ih =>
    by_cases e : j = k
    · rw [Shape.run,ite_eq_left e]
      have u : Shape.act k k x (Shape.mark j t) = Shape.plug k (Shape.act k k x t) x := ite_eq_left e
      rw [u]
      have z := Shape.plug_live l (Shape.act k k x t)
      have a : (Shape.run k id t).size + x.size ≤ (Shape.plug k (Shape.act k k x t) x).size :=
        Nat.le_trans (by rw [Nat.add_comm]; exact Nat.add_le_add_left ih.1 _) z
      exact ⟨Nat.le_trans (Nat.le_add_right _ _) a,fun _ => a⟩
    · have u : Shape.act k k x (Shape.mark j t) = .mark j (Shape.act k k x t) := ite_eq_right e
      rw [Shape.run,ite_eq_right e,u,Shape.size,Shape.size]
      refine ⟨Nat.succ_le_succ ih.1,?_⟩
      intro p
      have := ih.2 ((List.mem_cons.mp p).resolve_left (Ne.symm e))
      omega

theorem pivot_lower (h : Real (K i) d q) (l : Live d (context q))
    (g : Real (D i) d f) (p : Live d f) :
    (line q).1.size + (body d f).size ≤ (ask q f).1.size := by
  unfold line
  rw [ask_body h (Nat.le_refl d) g (Nat.le_refl d),ask_at h (Nat.le_refl d)]
  exact (Shape.act_lower _ _ p).2 (named h l)

end Matching.Callback
