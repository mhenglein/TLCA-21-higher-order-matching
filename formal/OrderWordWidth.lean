import OrderWordCapacity

/-! The lower bound applies to arbitrary intermediate simple types. -/
namespace Matching.OrderWord

variable {Γ Δ : Ctx} {l : List (Letter Γ)} {h : Unary Γ}

def image (E : Sub Δ Γ) (e : Assignment Two Γ) : Assignment Two Δ :=
  fun i => eval zeros e (E i)

theorem retract (E : Sub Δ Γ) (d : Letter Γ → Tm Δ D)
    (p : ∀ i, Conv (sub E (d i)) (.var i)) (u : Unary Γ) :
    2^Γ.length ≤ capacity Δ := by
  obtain ⟨b,r,n,g⟩ := many u
  have nd : (b.map (image E)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ n
    intro x y ne e
    apply ne
    funext a i
    cases u i
    have s := (p i).semantic zeros x
    have t := (p i).semantic zeros y
    rw [eval_sub] at s t
    exact s.symm.trans ((congrArg (fun j : Assignment Two Δ => eval zeros j (d i)) e).trans t)
  have cover : b.map (image E) ⊆ envs Δ := by
    intro e q
    obtain ⟨f,m,rfl⟩ := List.mem_map.mp q
    exact covers (fun j => low (E j) (g f m))
  have z := nd.length_le_of_subset cover
  rwa [List.length_map,r,count_envs] at z

theorem lower (E : Sub Δ Γ) (d : Letter Γ → Tm Δ D)
    (n : l.Nodup) (all : ∀ i, i ∈ l)
    (p : Holds (read l) (rebuilt h (fun i => sub E (d i)) l))
    (q : Holds (read l.reverse) (rebuilt h (fun i => sub E (d i)) l.reverse)) :
    2^Γ.length ≤ capacity Δ :=
  retract E d (forced n all p q) h

def countFns : Ctx → Nat
  | [] => 0
  | .atom _ :: t => countFns t
  | .arr _ _ :: t => countFns t + 1

def Fits (m : Nat) (Δ : Ctx) := ∀ a b, (a ⇒ b) ∈ Δ → (possible (a ⇒ b)).length ≤ 2^m

theorem upper {m : Nat} (fit : Fits m Δ) : capacity Δ ≤ 2^(m * countFns Δ) := by
  induction Δ with
  | nil => simp [capacity,countFns]
  | cons a Δ ih =>
    have v := ih (fun c d p => fit c d (List.mem_cons_of_mem _ p))
    cases a with
    | atom _ => rw [capacity,countFns]; change 1 * _ ≤ _; rwa [Nat.one_mul]
    | arr a b =>
      rw [capacity,countFns,Nat.mul_add,Nat.mul_one,Nat.pow_add,Nat.mul_comm]
      exact Nat.mul_le_mul v (fit a b List.mem_cons_self)

theorem width (E : Sub Δ Γ) (d : Letter Γ → Tm Δ D)
    (n : l.Nodup) (all : ∀ i, i ∈ l)
    (p : Holds (read l) (rebuilt h (fun i => sub E (d i)) l))
    (q : Holds (read l.reverse) (rebuilt h (fun i => sub E (d i)) l.reverse))
    {m : Nat} (fit : Fits m Δ) : Γ.length ≤ m * countFns Δ := by
  apply Nat.le_of_not_lt
  intro k
  exact Nat.not_lt_of_ge (Nat.le_trans (lower E d n all p q) (upper fit))
    (Nat.pow_lt_pow_right (by decide) k)

end Matching.OrderWord
