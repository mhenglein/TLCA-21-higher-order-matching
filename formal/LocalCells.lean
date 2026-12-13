import Cells

namespace Matching.Cellular
variable {Γ Δ : Ctx} {a b : Ty} {i k : Nat} {I : Type}

theorem combine (s : Small I) (x : Var Δ a) (le : cap a ≤ k)
    {g : Recipe I [a] (.atom i)} (h : Kit i [a] (.atom i) (cap a) true g)
    (v : I → Family Γ Δ (.atom i))
    (p : ∀ j, Local i Γ Δ (.atom i) k true (v j)) :
    Local i Γ Δ (.atom i) k true (fun e d => ask g (d x) (fun j => v j e d)) := by
  unfold Local at p
  obtain ⟨J,r⟩ := Classical.axiomOfChoice p
  obtain ⟨z,r⟩ := Classical.axiomOfChoice r
  obtain ⟨u,r⟩ := Classical.axiomOfChoice r
  obtain ⟨y,r⟩ := Classical.axiomOfChoice r
  obtain ⟨f,r⟩ := Classical.axiomOfChoice r
  let ρ : Ren [a] Δ := fun {_} j => match j with
    | .vz => x
    | .vs j => nomatch j
  let w : (Σ j, J j) → Signal Γ := fun ⟨j,l⟩ => u j l
  let b : Recipe (Σ j, J j) Δ (.atom i) := fun q d =>
    g (fun j => f j (fun l => q ⟨j,l⟩) d) (pull ρ d)
  refine ⟨_,s.total z,w,fun ⟨j,l⟩ => y j l,b,⟨?_,?_⟩,?_⟩
  · intro X R c q d l m
    exact (h.remap ρ).natural c (fun a j => f j (fun l => q a ⟨j,l⟩) (d a)) d
      (fun j => (r j).1.natural c (fun a t => q a ⟨j,t⟩) d (fun t => l ⟨j,t⟩) m) m
  · intro Θ τ holes n bd ok
    have rep (j : I) := (r j).1.build τ (fun l => holes ⟨j,l⟩) bd (fun l => ok ⟨j,l⟩)
    obtain ⟨t,e⟩ := Classical.axiomOfChoice rep
    obtain ⟨t',l,d,m⟩ := ((h.remap ρ).larger le).build τ t bd
      (fun j => ⟨(e j).1,(e j).2.1⟩)
    refine ⟨t',l,d,fun env => ?_⟩
    rw [m]
    exact congrArg (fun v => g v (pull ρ (pull τ env)))
      (funext fun j => (e j).2.2 env)
  · intro e d
    unfold b ask
    have eq : @pull [a] Δ ρ (raw d) = @one a (d x) := by
      funext _ j
      cases j with
      | vz => rfl
      | vs j => cases j
    rw [eq]
    exact congrArg (fun v => g v (one (d x))) (funext fun j => (r j).2 e d)

/-- Abstraction consumes one unit. On definable arguments the new
    function computes exactly the observed body. -/
theorem bind {t : Family Γ (a :: Δ) b} (p : Local i Γ (a :: Δ) b k true t) :
    ∃ f : Family Γ Δ (a ⇒ b), Local i Γ Δ (a ⇒ b) (k+1) true f ∧
      ∀ (e : Env Γ) (d : Env Δ) (x : D a), f e d x.val = t e (add x d) := by
  obtain ⟨I,s,u,c,g,r,h⟩ := p
  refine ⟨fun e d x => g (fun j => u j e) (extend x (raw d)),⟨I,s,u,c,_,r.bind,fun _ _ => rfl⟩,
    fun e d x => ?_⟩
  rw [h,add_raw]

theorem head (Γ : Ctx) (a : Ty) : Local i Γ [a] a (cap a) false (fun _ d => (d .vz).val) :=
  ⟨Empty,noHoles,(Empty.elim : Empty → Signal Γ),fun j => Empty.elim j,_,Kit.project .vz,
    fun _ _ => rfl⟩

theorem inject {t : Family Γ [] b} (p : Local i Γ [] b k true t) :
    Local i Γ [a] b k true (fun e _ => t e nil) := by
  obtain ⟨I,s,u,c,g,r,h⟩ := p
  let ρ : Ren [] [a] := fun j => nomatch j
  refine ⟨I,s,u,c,_,r.remap ρ,fun e d => ?_⟩
  have eq : @pull [] [a] ρ (raw d) = @raw [] nil := by funext _ j; cases j
  rw [eq]
  exact h e nil

theorem output (x : Var Γ a) {f : Family Γ [a] (.atom i)}
    (p : Local i Γ [a] (.atom i) (cap a) false f) :
    Gen i Γ (fun e => f e (add (e x) nil)) := by
  obtain ⟨I,s,u,c,g,r,h⟩ := p
  have w : (fun e => f e (add (e x) nil)) =
      (fun e => ask g (e x) (fun j => u j e)) := funext fun e => h e _
  rw [w]
  exact Gen.node s x r.asLong c

end Matching.Cellular
