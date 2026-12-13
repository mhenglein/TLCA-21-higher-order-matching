import GroundSite

/-! A finite disjunction of ordinary matching inputs. Every branch
    uses the same unknown context. Conjunction uses a rigid constructor. -/
namespace Matching.GroundSite
open Exposure

variable {Γ : Ctx} {i : Nat}

abbrev Out (Γ : Ctx) (i : Nat) := Tm Γ (Base i)
def bin (r : Nat) (x y : Out Γ i) : Out Γ i :=
  .app (.app (.con r : Tm _ (Base i ⇒ Base i ⇒ Base i)) x) y

theorem pair_iff (r : Nat) (x y u v : Out [] i) :
    Conv (bin r x y) (bin r u v) ↔ Conv x u ∧ Conv y v := by
  constructor
  · intro h
    have z := (Code.app.inj h.same_nf).2
    exact ⟨conv_iff.mpr (Code.app.inj z.1).2.2,conv_iff.mpr z.2⟩
  · rintro ⟨p,q⟩
    exact .app (.app (.refl _) p) q

def get (side : Bool) (c : Code) : Code :=
  match c with
  | .app _ (.app _ _ x) y => if side then y else x
  | _ => .con 0

def read (s : Bool) (t : Out [] i) := Focus.propose i 0 (get s (nf t))

theorem read_iff (r : Nat) (x y t : Out [] i) :
    Conv (bin r x y) t ↔
    check (bin r (read false t) (read true t)) t = true ∧
      Conv x (read false t) ∧ Conv y (read true t) := by
  rw [check_iff,← pair_iff r]
  refine ⟨fun h => ?_,fun h => h.2.trans h.1⟩
  have a : Conv (bin r x y) (bin r (read false t) (read true t)) := by
    rw [read,read,← h.same_nf,pair_iff]
    exact ⟨(Focus.proposal x 0).symm,(Focus.proposal y 0).symm⟩
  exact ⟨a.symm.trans h,a⟩

structure Branch (Γ : Ctx) (i : Nat) where
  left : Out Γ i
  right : Out [] i

def Branch.problem (p : Branch Γ i) : Problem := ⟨Γ,Base i,p.left,p.right⟩
def Branch.sat (p : Branch Γ i) (σ : Sub Γ []) := Conv (sub σ p.left) p.right

def merge (p q : Branch Γ i) : Branch Γ i := ⟨bin 0 p.left q.left,bin 0 p.right q.right⟩

theorem both (p q : Branch Γ i) (σ : Sub Γ []) :
    (merge p q).sat σ ↔ p.sat σ ∧ q.sat σ := pair_iff 0 _ _ _ _

def plug (f : Tm Γ (Base i ⇒ Base i)) (v t : Out [] i) : Branch Γ i :=
  ⟨.app f (sub empty v),t⟩

theorem plug_iff (f : Tm Γ (Base i ⇒ Base i)) (v t : Out [] i) (σ : Sub Γ []) :
    (plug f v t).sat σ ↔ Conv (.app (sub σ f) v) t := by
  simp only [Branch.sat,plug,sub,Focus.sub_closed]

inductive Expr (Γ : Ctx) (i : Nat) where
  | leaf (x : Out Γ i)
  | gate (f : Tm Γ (Base i ⇒ Base i)) (child : Expr Γ i)
  | fork (r : Nat) (l u : Expr Γ i)

def term : Expr Γ i → Out Γ i
  | .leaf x => x
  | .gate f e => .app f (term e)
  | .fork r l u => bin r (term l) (term u)

def branches : Expr Γ i → Out [] i → List (Branch Γ i)
  | .leaf x, t => [⟨x,t⟩]
  | .gate f e, t =>
    merge (plug f (.con 0) t) (plug f (.con 1) t) ::
    (options i t).flatMap fun v => (branches e v).map (merge (plug f v t))
  | .fork r l u, t =>
    let x := read false t
    let y := read true t
    if check (bin r x y) t then
      (branches l x).flatMap fun p => (branches u y).map (merge p)
    else []

theorem exact_branches (σ : Sub Γ []) (e : Expr Γ i) (t : Out [] i) :
    (∃ p ∈ branches e t, p.sat σ) ↔ Conv (sub σ (term e)) t := by
  induction e generalizing t with
  | leaf x => simp only [branches,List.mem_singleton,exists_eq_left]; rfl
  | gate f e ih =>
    rw [term,sub,split,branches]
    simp only [List.mem_cons,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨_,rfl|⟨v,m,q,n,rfl⟩,s⟩
      · exact .inl (by simpa only [both,plug_iff] using s)
      · rw [both,plug_iff] at s
        exact .inr ⟨v,m,s.1,(ih v).mp ⟨q,n,s.2⟩⟩
    · rintro (⟨l,r⟩|⟨v,m,p,q⟩)
      · exact ⟨_,Or.inl rfl,by rw [both,plug_iff,plug_iff]; exact ⟨l,r⟩⟩
      · obtain ⟨u,n,k⟩ := (ih v).mpr q
        exact ⟨_,Or.inr ⟨v,m,u,n,rfl⟩,by rw [both,plug_iff]; exact ⟨p,k⟩⟩
  | fork r l u left right =>
    change _ ↔ Conv (bin r (sub σ (term l)) (sub σ (term u))) t
    rw [read_iff,branches]
    split
    · next h =>
      rw [and_iff_right h,← left,← right]
      simp only [List.mem_flatMap,List.mem_map]
      constructor
      · rintro ⟨_,⟨p,m,q,n,rfl⟩,s⟩
        exact ⟨⟨p,m,((both _ _ _).mp s).1⟩,⟨q,n,((both _ _ _).mp s).2⟩⟩
      · rintro ⟨⟨p,m,a⟩,⟨q,n,b⟩⟩
        exact ⟨_,⟨p,m,q,n,rfl⟩,(both _ _ _).mpr ⟨a,b⟩⟩
    · next h => simp [h]

end Matching.GroundSite
