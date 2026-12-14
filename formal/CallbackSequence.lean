import CallbackRigid

namespace Matching.Callback

open CompleteHead (Clean)

variable {Γ : Ctx} {a : Ty} {M i n : Nat} {B : Labels Γ} {A : Sig}
  {t : Tm Γ a} {V : Batch Γ (O i)} {w : Tm Γ (O i)}

theorem at_rigid (z : Measure) (e : Env Γ)
    (p : ∀ k, readings e V k = up (O i) false (z k)) : readings e V = z := funext p

theorem forget (e : Env Γ) (h : Slack (readings e V)) (n : Nat) :
    Paid (readings e (extra V n (.con 0))) := by
  obtain ⟨l,u,f⟩ := h
  refine ⟨n :: l,u,?_⟩
  intro j m
  have ne : j ≠ n := fun q => m (List.mem_cons.mpr (.inl q))
  unfold readings
  rw [extra_skip _ _ ne]
  exact f j (fun x => m (List.mem_cons_of_mem _ x))

theorem Rigid.stop (p : Rigid A M B w) : Path A M B w := by
  obtain ⟨k,X,h,q,c,v,r⟩ := p
  cases q with
  | false =>
    refine ⟨_,_,h.endAt,Sound.ground h.fixed ?_,c⟩
    intro d e s
    obtain ⟨z,u,y,_⟩ := r d e s
    rw [at_rigid z _ u]
    exact y
  | true =>
    have dr : Drop B (.con 0) w := fun _ d _ => v rfl d
    have k' := h.endAt.add (v := .con 0) ⟨.inr ⟨_,rfl⟩,.inr ⟨_,rfl,rfl⟩⟩ dr
    refine ⟨_,_,k',Sound.ground k'.fixed ?_,c⟩
    intro d e s
    obtain ⟨z,u,_,y⟩ := r d e s
    exact forget e ((congrArg Slack (at_rigid z _ u)).mpr (y rfl)) k

theorem Rigid.finish (h : Rigid A M B t) (q : Limited M a) : Enough A M B t := by
  induction a with
  | atom => exact h.stop
  | arr a b _ ih =>
    exact fun _ p => ih (h.step p q.1) q.2.2

end Matching.Callback
