import InterpolationBound
import Fourth

/-! Rigid-layer pruning works for the open probes of a positive suite.
    All probes use the same witness. The argument contexts need not agree. -/
namespace Matching.Positive

open Visibility Ground
variable {a b : Ty} {Γ : Ctx} {F : Frame} {t : Tm [] a}

theorem safe_open (u : Tm Γ a) :
    Safe a (fun _ => eval rigid reflectVars u) := by
  apply safe_term u (fun _ => reflectVars)
  intro b i
  exact (safe_reads_bare b).2 _ (bare_var b i.level)

theorem safe_fill (s : Args Γ a) (v : Mode → Tm Γ a)
    (h : Safe a (fun i => eval rigid reflectVars (v i))) :
    Safe (.atom a.result) (fun i => eval rigid reflectVars (fill s (v i))) := by
  induction s with
  | stop => exact h
  | more u s ih =>
    rw [Safe] at h
    exact ih (fun i => .app (v i) u) (h _ (safe_open u))

theorem uniform_probe (l : Long t) (p : Probe a) :
    ∃ bad : List Nat, bad.length ≤ heads (nf (ask p t)) ∧
      ∀ k, k ∉ bad → Conv (ask p t) (ask p (layer t (some k))) := by
  have e (w : Tm [] a) :
      eval rigid reflectVars (ren (top (Γ := p.ctx)) w) = eval rigid reflectVars w := by
    rw [eval_ren]
    congr 1
    funext _ i
    cases i
  have h : Safe a (fun i => eval rigid reflectVars
      (ren (top (Γ := p.ctx)) (layer t i))) := by
    simp only [e]; exact layer_safe l
  have s := @safe_fill a p.ctx p.args (fun i => ren top (layer t i)) h
  have keep : layer t none = t := congrArg Prod.fst (intact t closedRoles false 0)
  obtain ⟨bad,d,z⟩ := (safe_reads_bare _).1 _ s p.ctx.length
  change bad.length + 0 ≤ heads (nf (ask p (layer t none))) at d
  rw [keep] at d
  refine ⟨bad,d,?_⟩
  intro k m
  have q : nf (ask p (layer t (some k))) = nf (ask p (layer t none)) := z k m
  rw [keep] at q
  exact conv_iff.mpr q.symm

def hitCount (F : Frame) (a : Ty) := (keys F a).rows.length * peak (F.pool.map heads)

theorem combined (l : Long t) (ps : List (Probe a))
    (m : ∀ p ∈ ps, nf (ask p t) ∈ F.pool) :
    ∃ bad : List Nat, bad.length ≤ ps.length * peak (F.pool.map heads) ∧
      ∀ k, k ∉ bad → Passes t (layer t (some k)) ps := by
  induction ps with
  | nil => exact ⟨[],Nat.zero_le _,by intro _ _ _ h; cases h⟩
  | cons p ps ih =>
    obtain ⟨S,d,q⟩ := uniform_probe l p
    obtain ⟨T,h,r⟩ := ih (fun u i => m u (List.mem_cons_of_mem _ i))
    have le : heads (nf (ask p t)) ≤ peak (F.pool.map heads) :=
      le_peak (List.mem_map.mpr ⟨_,m p List.mem_cons_self,rfl⟩)
    refine ⟨T ++ S,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      exact Nat.add_le_add h (Nat.le_trans d le)
    · intro k n u i
      rcases List.mem_cons.mp i with rfl | j
      · exact q _ (fun a => n (List.mem_append_right _ a))
      · exact r _ (fun b => n (List.mem_append_left _ b)) _ j

theorem suite_layer (l : Long t) {ps : List (Probe a)} (s : PositiveSuite F t ps) :
    ∃ k ≤ hitCount F a, Passes t (layer t (some k)) ps := by
  obtain ⟨bad,d,q⟩ := combined (F := F) l ps (fun p m => (s.2 p m).2)
  have m : bad.length ≤ hitCount F a := Nat.le_trans d (Nat.mul_le_mul_right _ s.1)
  obtain ⟨k,e,z⟩ := missing bad m
  exact ⟨k,e,q k z⟩

/-- Every definable closed long form admits one cut preserving every
    successful syntactic test on this finite frame, at any order. -/
theorem preserve_layer (F : Frame) (l : Long t) :
    ∃ k ≤ hitCount F a,
      Preserves F a [] (F.denote t) (F.denote (layer t (some k))) := by
  obtain ⟨ps,s,h⟩ := finite_tests F t
  obtain ⟨k,d,m⟩ := suite_layer l s
  exact ⟨k,d,h _ m⟩

theorem ranked_suite {P : Problem} {r : Nat → Nat} (m : a ∈ P.unknowns)
    (h : allowed (countFunctions r) true a) :
    SuiteBound P a ((hitCount (frame P.rhs) a + 1) * largest P (countFunctions r)) := by
  intro t l g ps s
  obtain ⟨k,d,q⟩ := suite_layer l s
  have root : a ∈ P.palette := List.mem_flatMap.mpr
    ⟨a,List.mem_append_left _ m,a.mem_pieces⟩
  have ctx : RoleOK P (countFunctions r) closedRoles := ⟨by simp,by intro _ x; cases x⟩
  obtain ⟨u,p,z⟩ := (prune_weight P _ k t closedRoles ctx g 0).1 l root false
    (fun _ => h) (Nat.zero_le _)
  refine ⟨_,u,p,?_,q⟩
  rw [count_expense,Nat.sub_zero] at z
  rw [Nat.succ_mul]
  exact Nat.le_trans z (Nat.add_le_add (Nat.mul_le_mul_right _ d) (weight_le _ root))

end Matching.Positive
