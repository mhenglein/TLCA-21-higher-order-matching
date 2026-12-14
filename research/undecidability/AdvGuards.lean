import AdvRebuild

/-! Eliminate all guards on one designated selector slot. Each guard
gets its own inaccessible rigid head. The remaining parameters have
arbitrary types and can vary from one row to the next. -/
namespace Matching.Adversary

variable {Γ Δ Θ : Ctx} {a b : Ty} {i n : Nat}

structure Guard (Γ : Ctx) (i n : Nat) where
  {ctx : Ctx}
  rest : Sub Γ ctx
  children : Fin n → Tm ctx (O i)

def Guard.original (g : Guard Γ i n) : Row (K i n :: Γ) i :=
  ⟨slift g.rest, args (.var .vz) (fun j => ren shift (g.children j))⟩

def Guard.pick (g : Guard Γ i n) (j : Fin n) : Row (K i n :: Γ) i :=
  ⟨push (proj i j) g.rest, g.children j⟩

def Guard.stop (g : Guard Γ i n) : Row (K i n :: Γ) i :=
  ⟨push (ignore n (.var .vz)) (fun x => ren shift (g.rest x)), .var .vz⟩

def Guard.tests (g : Guard Γ i n) : List (Row (K i n :: Γ) i) :=
  g.stop :: (List.finRange n).map g.pick

theorem specialize (g : Guard Γ i n) {t : Body Γ i n} (h : g.original.pass t)
    (z : Tm Θ (K i n)) (ρ : Sub g.ctx Θ) :
    Conv (sub (push z (fun x => sub ρ (g.rest x))) t)
      (args z (fun j => sub ρ (g.children j))) := by
  have q := Conv.subst (push z ρ) h
  unfold Guard.original at q
  dsimp only at q
  rw [sub_sub,args_sub] at q
  have eq : (fun {a} (x : Var (K i n :: Γ) a) =>
      sub (push z ρ) (slift g.rest x)) = @push _ _ _ z (fun x => sub ρ (g.rest x)) := by
    funext _ x
    cases x with
    | vz => rfl
    | vs x => rw [slift,sub_ren]; rfl
  rw [eq] at q
  simp only [sub_ren,sub,push,shift] at q
  exact q

theorem to_tests (g : Guard Γ i n) {t : Body Γ i n} (h : g.original.pass t) :
    ∀ q ∈ g.tests, q.pass t := by
  intro q m
  rcases List.mem_cons.mp m with rfl | m
  · have p := specialize g h (ignore n (.var .vz : Tm (O i :: g.ctx) (O i)))
      (Live.asSub shift)
    simp only [Live.as_ren] at p
    exact p.trans (ignore_args _ _)
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    have p := specialize g h (proj i j) vars
    simp only [sub_id] at p
    exact p.trans (proj_args j _)

theorem under_put (σ : Sub (a :: Γ) Δ) (z : Tm (a :: Γ) a) (t : Tm (a :: Γ) b) :
    sub σ (sub (put z) t) = sub (push (sub σ z) (fun x => σ (.vs x))) t := by
  rw [sub_sub]
  congr 1
  funext _ x
  cases x <;> rfl

theorem sub_ignore (n : Nat) (s : Tm Γ (O i)) (σ : Sub Γ Δ) :
    Conv (sub σ (ignore n s)) (ignore n (sub σ s)) := by
  apply by_eval
  intro e
  rw [eval_sub]
  apply run_ext (i := i) (n := n)
  intro x
  rw [read_ignore,read_ignore,eval_sub]

theorem use_copy (g : Guard Γ i n) (t : Body Γ i n)
    (p : ∀ j, (g.pick j).pass t) : g.original.pass (copy t) := by
  unfold Row.pass Guard.original copy
  dsimp only
  rw [args_sub]
  apply args_congr (.refl _)
  intro j
  rw [under_put]
  refine Conv.trans ?_ (Conv.rename shift (p j))
  unfold Guard.pick
  dsimp only
  rw [ren_sub]
  apply sub_congr
  intro _ x
  cases x with
  | vz =>
    exact (sub_proj _ _).trans ((show Conv (ren shift (proj i j)) (proj i j) by
      rw [← Live.as_ren]
      exact sub_proj _ _).symm)
  | vs x => exact .refl _

theorem use_stop (g : Guard Γ i n) (t : Body Γ i n) (p : g.stop.pass t)
    (s : Tm (K i n :: g.ctx) (O i)) :
    Conv (sub (push (ignore n s) (fun x => ren shift (g.rest x))) t) s := by
  have h := Conv.subst (push s (Live.asSub shift)) p
  unfold Guard.stop at h
  dsimp only at h
  rw [sub_sub,sub,push] at h
  refine Conv.trans ?_ h
  apply sub_congr
  intro _ x
  cases x with
  | vz =>
    exact (sub_ignore n (.var .vz : Tm (O i :: g.ctx) (O i)) (push s (Live.asSub shift))).symm
  | vs x =>
    simp only [push,sub_ren,shift]
    exact (show Conv (sub (Live.asSub shift) (g.rest x)) (ren shift (g.rest x)) from
      by rw [Live.as_ren]; exact .refl _).symm

theorem of_tests (g : Guard Γ i n) (t : Body Γ i n) (h : ∀ q ∈ g.tests, q.pass t) :
    g.original.pass (rebuild t) := by
  have u := use_copy g t fun j => h _ (List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩))
  have w := use_stop g t (h _ List.mem_cons_self) (sub g.original.give (copy t))
  unfold Row.pass rebuild
  rw [under_put]
  refine Conv.trans ?_ (w.trans u)
  apply sub_congr
  intro _ x
  cases x with
  | vz => exact sub_ignore _ _ _
  | vs x => exact .refl _

def original (gs : List (Guard Γ i n)) (qs : List (Row (K i n :: Γ) i)) :=
  gs.map Guard.original ++ qs

def reduced (gs : List (Guard Γ i n)) (qs : List (Row (K i n :: Γ) i)) :=
  gs.flatMap Guard.tests ++ qs

theorem guards_iff (gs : List (Guard Γ i n)) (qs : List (Row (K i n :: Γ) i))
    (l : leafRows qs = true) :
    HasBody (original gs qs) ↔ HasBody (reduced gs qs) := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨t,?_⟩
    intro q m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨g,a,b⟩ := List.mem_flatMap.mp m
      exact to_tests g (h _ (List.mem_append_left _ (List.mem_map.mpr ⟨g,a,rfl⟩))) q b
    · exact h _ (List.mem_append_right _ m)
  · rintro ⟨t,h⟩
    refine ⟨rebuild t,?_⟩
    intro q m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨g,a,rfl⟩ := List.mem_map.mp m
      exact of_tests g t fun q b => h q (List.mem_append_left _ (List.mem_flatMap.mpr ⟨g,a,b⟩))
    · exact leaf_pass t q (List.all_eq_true.mp l q m) (h _ (List.mem_append_right _ m))

def solve (gs : List (Guard Γ i n)) (qs : List (Row (K i n :: Γ) i)) :=
  decideLeaves (reduced gs qs)

theorem solve_iff (gs : List (Guard Γ i n)) (qs : List (Row (K i n :: Γ) i))
    (h : leafRows (reduced gs qs) = true) :
    solve gs qs = true ↔ Solvable (problem (original gs qs)) := by
  have l : leafRows qs = true :=
    List.all_eq_true.mpr fun q m => List.all_eq_true.mp h q (List.mem_append_right _ m)
  exact (leaves_iff _ h).trans ((guards_iff gs qs l).symm.trans (packed _).symm)

end Matching.Adversary
