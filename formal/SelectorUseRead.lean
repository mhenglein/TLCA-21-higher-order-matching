import SelectorUseSupport

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

variable {Γ Δ : Ctx} {a b : Ty} {n r : Nat} {v : Family Γ a}
  {f : Family Γ (a ⇒ b)}

theorem Pays.app (p : Pays Head n f) (h : Pays Long r v) :
    Pays Head (n+r) (fun m => .app (f m) (v m)) := by
  obtain ⟨t,L,g,w,e⟩ := p
  obtain ⟨u,K,k,j,x⟩ := h
  refine ⟨_,L ++ K,.app g k,?_,?_⟩
  · rw [List.length_append,both_sizes]
    omega
  · exact fun m y => (e m fun _ z => y _ (List.mem_append_left _ z)).app
      (x m fun _ z => y _ (List.mem_append_right _ z))

theorem Pays.drop {l : Tm Γ a → Prop} (p : Pays l n v) (h : r ≤ n) : Pays l r v := by
  obtain ⟨t,L,g,w,e⟩ := p
  exact ⟨t,L,g,by omega,e⟩

theorem Pays.fixed {l : Tm Γ a → Prop} {t : Tm Γ a} (p : l t) : Pays l (size t) (fun _ => t) :=
  ⟨t,[],p,by simp,fun _ _ => .refl _⟩

theorem both (a : Ty) :
    (∀ {Γ : Ctx} {n} {u : Family Γ a}, Safe n a u → Pays Long n u) ∧
    (∀ {Γ : Ctx} {n} {u : Family Γ a}, Pays Head n u → Safe n a u) := by
  induction a with
  | atom =>
    refine ⟨fun z => z,?_⟩
    rintro _ _ _ ⟨t,L,g,w,e⟩
    exact ⟨_,L,Long.base g,w,e⟩
  | arr a b l r =>
    constructor
    · intro Γ n u h
      have x : Safe 1 a (fun _ => (.var .vz : Tm (a :: Γ) a)) :=
        l.2 (Pays.fixed (t := (.var .vz : Tm (a :: Γ) a)) (Head.var _))
      obtain ⟨t,L,g,w,e⟩ := r.1 (h shift _ x)
      exact ⟨.lam t,L,.lam g,w,fun m y => (Conv.eta _).trans (.lam (e m y))⟩
    · intro Γ n u h Δ ρ v p
      exact r.2 ((Pays.app (Pays.weaken (q := false) h ρ) (l.1 p)).drop (Nat.le_succ _))

theorem Safe.read (h : Safe n a v) : Pays Long n v := (both _).1 h
theorem Pays.safe (h : Pays Head n v) : Safe n a v := (both _).2 h

end Matching.SelectorUse
