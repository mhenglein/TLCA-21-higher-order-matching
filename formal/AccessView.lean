import Access

namespace Matching.Demand
open Visibility
variable {F : Frame} {a b : Ty} {Γ : Ctx}

/-- An observation of a reflected neutral uses a single slot of its
    neutral code. Its other inputs can be arbitrary semantic tables. -/
theorem trace (F : Frame) (a : Ty) (s : Frame.PartialCode) (p : Path F a)
    {c : Code} (h : see F a ((F.view a).up s) p = some c) :
    ∃ n d, s n = some d ∧ heads d ≤ heads c ∧
      ∀ t, t n = some d → see F a ((F.view a).up t) p = some c := by
  induction a generalizing s with
  | atom i =>
    obtain ⟨l,m,w⟩ := (F.clipped s p.val c).mp h
    exact ⟨_,_,m,Nat.le_refl _,fun t e => (F.clipped _ _ _).mpr ⟨l,e,w⟩⟩
  | arr a b _ ih =>
    obtain ⟨x,p⟩ := p
    obtain ⟨n,d,v,l,u⟩ := ih (fun n => Frame.combine a (s n) ((F.view a).down x n)) p h
    cases e : s n with
    | none => rw [e] at v; cases v
    | some z =>
      refine ⟨n,z,e,?_,fun t m => u (fun n => Frame.combine a (t n) ((F.view a).down x n)) ?_⟩
      · rw [e] at v
        cases q : (F.view a).down x n <;> rw [q] at v
        · cases v
        · cases v; exact Nat.le_trans (Nat.le_add_right _ _) l
      · rw [m]; rwa [e] at v

def Down (F : Frame) (a : Ty) :=
  ∀ x : F.Value a, ∀ n c, (F.view a).down x n = some c →
    ∃ p d, Test F a p ∧ see F a x p = some d ∧ heads d ≤ heads c ∧
      ∀ y, see F a y p = some d → (F.view a).down y n = some c

/-- A successful quotation can be recovered from one test. Conversely
    reflected neutrals are valid at every simple type. -/
theorem views (F : Frame) (a : Ty) :
    Down F a ∧ ∀ s, Valid F a ((F.view a).up s) := by
  induction a with
  | atom i =>
    refine ⟨?_,fun _ => rfl⟩
    intro x n c h
    have l : n < F.limit := by
      change F.read x n = _ at h
      unfold Frame.read at h
      split at h
      · assumption
      · cases h
    exact ⟨(⟨n,l⟩ : Fin F.limit),c,rfl,h,Nat.le_refl _,fun _ e => e⟩
  | arr a b ha hb =>
    constructor
    · intro x n c h
      let v := (F.view a).up (fun _ => some (.var n))
      change ((F.view b).down (x v) (n+1)).map Code.lam = some c at h
      obtain ⟨e,m,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨p,d,t,w,l,u⟩ := hb.1 (x v) _ _ m
      exact ⟨(v,p),d,(pair v p).mpr ⟨ha.2 _,t⟩,w,l,
        fun y z => Option.map_eq_some_iff.mpr ⟨e,u (y v) z,rfl⟩⟩
    · intro s
      apply arrow.mpr
      intro x
      let neutral := fun n => Frame.combine a (s n) ((F.view a).down x n)
      refine ⟨hb.2 neutral,?_⟩
      intro p c h
      obtain ⟨n,d,q,l,r⟩ := trace F b neutral p h
      unfold neutral at q
      cases fs : s n <;> rw [fs] at q
      · cases q
      cases fx : (F.view a).down x n <;> rw [fx] at q
      · cases q
      cases q
      obtain ⟨z,k,t,w,v,m⟩ := ha.1 x _ _ fx
      refine ⟨[z],fun _ i => (List.mem_singleton.mp i).symm ▸ t,?_,?_,?_⟩
      · intro y i
        rw [List.mem_singleton.mp i]
        exact ⟨k,w⟩
      · simp only [costs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,w,size]
        exact Nat.le_trans v (Nat.le_trans (Nat.le_add_left _ _) l)
      · intro y u
        apply r (fun n => Frame.combine a (s n) ((F.view a).down y n))
        rw [fs,m _ ((u _ List.mem_cons_self).trans w)]
        rfl

theorem neutral {e : Assignment F.Base Γ} (h : Ready F e)
    {t : Tm Γ a} (l : Head t) : Valid F a (eval F.interp e t) := by
  induction t with
  | var i => exact h i
  | con i => exact (views F _).2 _
  | lam => cases l
  | app f u ih _ =>
    cases l with
    | app z _ => exact (arrow.mp (ih h z) _).1

end Matching.Demand
