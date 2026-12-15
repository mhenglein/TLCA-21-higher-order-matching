import Windows
import Family

/-! The order-five family still forces n new functions in a single
    stretch. Every call to x stays at the same atom. -/
namespace Matching.StretchWidth
open Examples Counting Recall Visibility Live

theorem at_most_one {j : Nat} {m : Mark} (t : Tm (stack j) A)
    (e : m.getD (stack j).length = 1) : old m t ≤ 1 := by
  change old m t ≤ [0].length
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (unique t))
  intro i h
  obtain ⟨p,z⟩ := List.mem_filter.mp h
  apply List.mem_singleton.mpr
  have s := in_scope (mem.mp p)
  cases m with
  | none => change (stack j).length = 1 at e; omega
  | some d =>
    change d = 1 at e
    simp [before,fresh] at z
    omega

theorem needs_recent (n j k : Nat) (t : Tm (stack j) A) (l : Long t)
    (h : ∀ b, read (input b j) t = task b n j)
    (r : Roles (stack j)) (ordinary : r (mainVar j) = false)
    (m : Mark) (e : m.getD (stack j).length = 1)
    (p : Local k r false m t) : j + n ≤ k := by
  induction n generalizing j m with
  | zero =>
    have x := all_free t h
    have y := root_bound p
    have z := at_most_one t e
    omega
  | succ n ih =>
    obtain ⟨u,g,eq⟩ := must_call n j t l h
    rw [eq] at p h
    have v : Local k (more r false) false (some 1) u := by
      have z := p.2.2
      simp only [enter,Visibility.fixed,ordinary,Bool.false_eq_true,e,show R.result = A.result from rfl,
        ne_eq,not_true_eq_false,or_self,ite_false] at z
      exact z.2
    have z := ih (j+1) u g (advance n j u h) (more r false) ordinary (some 1) rfl v
    omega

theorem lower_aux (n k : Nat) (σ : Sub [Y] []) (s : Solves (instanceAt n) σ)
    (l : Long (σ .vz)) (v : Local k closedRoles false none (σ .vz)) : n ≤ k := by
  have h : nf (sub σ Counting.left) = nf (Recall.target n) := Conv.same_nf s
  erw [left_nf,target_code] at h
  generalize e : σ .vz = u at l h v
  cases l with
  | lam l =>
    rename_i t
    have z : ∀ b, read (input b 0) t = task b n 0 := by
      intro b
      unfold task
      change read (extend (sample (bin b)) reflectVars) t = _
      rw [word,bin]
      split
      · exact (Code.app.inj h).2.2
      · exact (Code.app.inj (Code.app.inj h).2.1).2.2
    exact Nat.le_trans (Nat.le_add_left _ _) (needs_recent n 0 k t l z
      (more closedRoles false) rfl none rfl v.2)

theorem lower (n k : Nat) (p : Within (instanceAt n) k) : n ≤ k := by
  obtain ⟨σ,s,f⟩ := p
  exact lower_aux n k σ s (f .vz).1 (f .vz).2

variable {Γ Δ : Ctx} {a : Ty} {m : Mark} {k : Nat}

theorem room (t : Tm Γ a) (len : Γ.length ≤ k+1) (one : 1 ≤ m.getD Γ.length) :
    recent m t ≤ k := by
  rw [← List.length_range' (s := 1) (step := 1) (n := k)]
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (unique t))
  intro i p
  obtain ⟨x,y⟩ := List.mem_filter.mp p
  have u := in_scope (mem.mp x)
  cases m with
  | none => cases y
  | some d =>
    change 1 ≤ d at one
    have z : d ≤ i := of_decide_eq_true y
    exact List.mem_range'.mpr ⟨i-1,by omega,by rw [Nat.one_mul]; omega⟩

theorem enter_one {b : Ty} (f : Tm Γ (a ⇒ b)) (r : Roles Γ) (m : Mark)
    (l : 1 ≤ Γ.length) (g : 1 ≤ m.getD Γ.length) : 1 ≤ (enter r m f).getD Γ.length := by
  rw [enter]
  split
  · exact l
  · exact g

theorem replay_ok (j : Nat) (q : Bool) (ρ : Ren (stack j) Γ) (r : Roles Γ)
    (lo : 1 ≤ Γ.length) (hi : Γ.length ≤ k+1) (one : 1 ≤ m.getD Γ.length) :
    Local k r q m (ren ρ (replay j)) := by
  induction j generalizing m q with
  | zero =>
    refine ⟨room _ hi one,room _ hi one,room _ hi (enter_one _ _ _ lo one),trivial⟩
  | succ j ih =>
    change Ren (D :: stack j) Γ at ρ
    erw [replay,ren,ren_ren]
    exact ⟨room _ hi one,room _ hi one,ih _ _ (enter_one _ _ _ lo one)⟩

theorem collect_ok (n j : Nat) (q : Bool) (r : Roles (stack j)) (one : 1 ≤ m.getD (stack j).length)
    (le : j+n ≤ k) : Local k r q m (collect n j) := by
  have lo : 1 ≤ (stack j).length := by rw [Recall.length]; omega
  have hi : (stack j).length ≤ k+1 := by rw [Recall.length]; omega
  induction n generalizing j m q with
  | zero =>
    have z := replay_ok j q (fun x => x) r lo hi one
    rw [ren_id] at z
    exact z
  | succ n ih =>
    let d := enter r m (.var (mainVar j))
    have e : 1 ≤ d.getD (stack j).length := enter_one _ _ _ lo one
    have z : 1 ≤ d.getD (stack (j+1)).length := by
      generalize d = w at e ⊢
      cases w with
      | none => rw [Option.getD_none,Recall.length]; omega
      | some _ => exact e
    exact ⟨room _ hi one,room _ hi one,room _ hi e,
      ih (j+1) _ _ z (by omega) (by rw [Recall.length]; omega) (by rw [Recall.length]; omega)⟩

theorem local_exact (n k : Nat) : Within (instanceAt n) k ↔ n ≤ k := by
  refine ⟨lower n k,fun h => ⟨_,success n,?_⟩⟩
  intro a x
  change Var [Y] a at x
  cases x with
  | vs x => cases x
  | vz =>
    refine ⟨.lam (collect_long n 0),?_,collect_ok n 0 _ _ (Nat.le_refl _) (by omega)⟩
    exact Nat.zero_le _

end Matching.StretchWidth
