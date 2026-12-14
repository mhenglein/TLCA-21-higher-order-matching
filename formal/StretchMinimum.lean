import StretchControl

namespace Matching.StretchOps

open Callback
open TraceCut (Trial)
open Visibility (heads)
open CompleteHead (Rates Clean charge normalize)

def weight (F : Frame) := peak (F.pool.map heads)

def Valid (F : Frame) (B : Labels Γ) (R : Plan Γ) (ps : List (Trial Γ)) (t : Tm Γ (O i)) :=
  ∀ p ∈ ps, Inputs B 0 (onTrial p) ∧ Permit B R (Constant p) ∧ Succeeds F t p

def Least (A : Sig) (r : Rates Γ) (ps : List (Trial Γ)) (t : Tm Γ (O i)) :=
  ∀ u, Clean A true u → Matches ps t u → fee r t ≤ fee r u

variable {Γ : Ctx} {i M N : Nat} {F : Frame} {B : Labels Γ} {A : Sig}
  {ps : List (Trial Γ)} {t u : Tm Γ (O i)} {r : Rates Γ} {R : Plan Γ}

theorem Valid.transfer (v : Valid F B R ps t) (h : Matches ps t u) : Valid F B R ps u := by
  intro p m
  obtain ⟨a,b,c,d⟩ := v p m
  refine ⟨a,b,c,?_⟩
  have e : F.denote (sub p.give t) = F.denote (sub p.give u) := (h _ m).semantic _ _
  unfold Frame.observe at d ⊢
  rwa [← e]

theorem Valid.family (v : Valid F B R ps t) (l : Long t) :
    ∃ L : List Nat, L.length ≤ ps.length * weight F ∧
      ∀ j, j ∉ L → Matches ps t (edit (some j) B R 0 t) := by
  induction ps with
  | nil => exact ⟨[],Nat.zero_le _,by intro _ _ _ m; cases m⟩
  | cons p ps ih =>
    obtain ⟨_,g,h⟩ := v p List.mem_cons_self
    obtain ⟨L,b,w⟩ := sparse g l
    obtain ⟨S,d,y⟩ := ih (fun _ m => v _ (List.mem_cons_of_mem _ m))
    refine ⟨L ++ S,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (ps.length * _)]
      exact Nat.add_le_add
        (Nat.le_trans b (le_peak (List.mem_map.mpr ⟨_,h.in_pool,rfl⟩))) d
    · intro j z q m
      rcases List.mem_cons.mp m with rfl | m
      · exact w _ (fun t => z (List.mem_append_left _ t))
      · exact y _ (fun t => z (List.mem_append_right _ t)) _ m

theorem Least.depth (q : Least A r ps t) (v : Valid F B R ps t)
    (price : Priced R r r) (ok : Prepared A R) (l : Long t) (h : Uses A t) :
    cuts B t ≤ ps.length * weight F := by
  obtain ⟨L,b,w⟩ := v.family l
  obtain ⟨j,le,u⟩ := Visibility.missing L b
  apply Nat.le_trans _ le
  exact Nat.le_of_not_lt (fun e =>
    Nat.not_lt_of_le (q _ (clean_edit ok ⟨(CompleteHead.ready _).1 l,h⟩ _ _) (w j u))
      (cheaper price (q := true) l (hit_of_long l (Nat.zero_le j) (by rw [Nat.zero_add];exact e))))

theorem Least.stable (q : Least A r ps t) (v : Valid F B R ps t) (f : Funded B r r) :
    Stable F A B true t := by
  intro u c g d
  exact Nat.not_lt_of_le (q _ c (fun p m =>
    g.test (v p m).1 (v p m).2.2)) (d _ _ f)

theorem minimize (f : Funded B r r) (g : Uses A t) (l : Long t) (ps : List (Trial Γ)) :
    ∃ u, Long u ∧ Uses A u ∧ Matches ps t u ∧ Least A r ps u := by
  let ok (u : Tm Γ (O i)) := Long u ∧ Uses A u ∧ Matches ps t u
  obtain ⟨u,⟨lo,v,p⟩,best⟩ := CompleteHead.least (fee r) (ok := ok)
    ⟨t,l,g,fun _ _ => .refl _⟩
  refine ⟨_,lo,v,p,?_⟩
  intro w c h
  obtain ⟨y,z,x,a,d⟩ := normalize (a := O i) (pay := fun x => (x : Nat))
    (fun h => h) f.1 c
  exact Nat.le_trans (best y ⟨z,x,fun j m =>
    (p j m).trans ((h j m).trans (a.subst j.give))⟩) d

end Matching.StretchOps
