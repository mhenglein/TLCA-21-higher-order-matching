import CallSource

/-! Choose one source and one argument vector independently of the
row budget. Finite stabilization is used only as an existence proof. -/
namespace Matching.CallSource

open Rows

variable {F : Frame} {K : Sig} {Γ : Ctx} {a : Ty} {k n : Nat} {hk : n ≤ k}
  {e : Env F n Γ} {H : Columns F n} {p : Slots n}

theorem finite_cut {X : Type} (xs : List X) (P : X → Nat → Prop)
    (p : ∀ x ∈ xs, ∃ l, ∀ k, l ≤ k → P x k) :
    ∃ l, ∀ k, l ≤ k → ∀ x ∈ xs, P x k := by
  induction xs with
  | nil => exact ⟨0,fun _ _ _ u => nomatch u⟩
  | cons x xs ih =>
    obtain ⟨j,h⟩ := p x List.mem_cons_self
    obtain ⟨m,g⟩ := ih (fun y r => p y (List.mem_cons_of_mem _ r))
    refine ⟨max j m,?_⟩
    intro k z y r
    rcases List.mem_cons.mp r with rfl | r
    · exact h _ (Nat.max_le.mp z).1
    · exact g _ (Nat.max_le.mp z).2 y r

theorem downward {v : Fin n → F.Value a} {m : Nat} (hm : n ≤ m)
    (le : m ≤ k) (d : Admits F K e a v (atBudget hk)) :
    Admits F K e a v (atBudget hm) := by
  apply Rows.transfer (z := grid F hm e) (w := grid F hk e) le
    (q := true) (v := v) d id
  intro b x g
  have w : Der K F.interp m (grid F hm e) b x false := .var g
  exact (reflect_reify K F.interp m b).2 _ _ ((reflect_reify K F.interp m b).1 _ _ w)

def Stable (F : Frame) (K : Sig) (e : Env F n Γ) (hk : n ≤ k) :=
  ∀ a ∈ Γ.flatMap Ty.pieces, ∀ v : Fin n → F.Value a,
    Admits F K e a v (atBudget hk) → Admits F K e a v none

theorem settled_over (F : Frame) (K : Sig) (e : Env F n Γ) (U : List Ty) :
    ∃ l, ∀ k, l ≤ k → ∀ hk : n ≤ k, ∀ a ∈ U, ∀ v : Fin n → F.Value a,
      Admits F K e a v (atBudget hk) → Admits F K e a v none := by
  let P := fun a k => ∀ hk : n ≤ k, ∀ v : Fin n → F.Value a,
    Admits F K e a v (atBudget hk) → Admits F K e a v none
  have one (a : Ty) : ∃ l, ∀ k, l ≤ k → P a k := by
    let T := (Table.ofList (List.finRange n) List.mem_finRange).fn (F.table a) (F.interp a 0)
    let R := fun (v : Fin n → F.Value a) k => ∀ hk : n ≤ k,
      Admits F K e a v (atBudget hk) → Admits F K e a v none
    have point (v : Fin n → F.Value a) : ∃ l, ∀ k, l ≤ k → R v k := by
      by_cases z : ∃ m, ∃ hm : n ≤ m, ¬ Admits F K e a v (atBudget hm)
      · obtain ⟨m,hm,f⟩ := z
        exact ⟨m,fun _ le _ r => (f (downward hm le r)).elim⟩
      · exact ⟨0,fun _ _ _ _ m hm =>
          Classical.byContradiction fun no => z ⟨m,hm,no⟩⟩
    obtain ⟨l,w⟩ := finite_cut T.rows R fun v _ => point v
    exact ⟨l,fun k z hk v => w k z v (T.covers v) hk⟩
  obtain ⟨l,w⟩ := finite_cut U P fun a _ => one a
  exact ⟨l,fun k z hk a m => w k z a m hk⟩

theorem settled (F : Frame) (K : Sig) (e : Env F n Γ) :
    ∃ l, ∀ k, l ≤ k → ∀ hk : n ≤ k, Stable F K e hk :=
  settled_over F K e (Γ.flatMap Ty.pieces)

theorem head_type {lim : Budget n} {v : Fin n → F.Value a}
    (p : Driven F K lim H e a v) : a ∈ Γ.flatMap Ty.pieces := by
  induction p with
  | @head a x _ => exact List.mem_flatMap.mpr ⟨a,x.mem,a.mem_pieces⟩
  | @app a b _ _ _ _ ih =>
    obtain ⟨t,m,q⟩ := List.mem_flatMap.mp ih
    exact List.mem_flatMap.mpr ⟨t,m,Ty.pieces_closed q (List.mem_cons_of_mem _
      (List.mem_append_right _ b.mem_pieces))⟩

theorem keep_head {v : Fin n → F.Value a} (s : Stable F K e hk)
    (d : Driven F K (atBudget hk) H e a v) : Driven F K none H e a v := by
  induction d with
  | head x u => exact .head x u
  | @app a b f x pf px ih =>
    obtain ⟨t,m,q⟩ := List.mem_flatMap.mp (head_type pf)
    have r : a ∈ Γ.flatMap Ty.pieces := List.mem_flatMap.mpr ⟨t,m,
      Ty.pieces_closed q (List.mem_cons_of_mem _ (List.mem_append_left _ a.mem_pieces))⟩
    exact .app ih (s a r x px)


def AtCode (F : Frame) (K : Sig) (H : Columns F n) (e : Env F n Γ)
    (a : Ty) (p : Slots n) (i : Fin n) (t : Code) :=
  ∃ l, ∀ k, l ≤ k → ∀ hk : n ≤ k, ∀ c : Letters n, c i = t →
    Origin F K (atBudget hk) H e a p c → Origin F K none H e a p c

/-- One row bounds every possible path. In a lambda the type fixes
the new domain. At an application the code records the domain. -/
theorem paths (F : Frame) (K : Sig) (H : Columns F n) (e : Env F n Γ)
    (a : Ty) (p : Slots n) (i : Fin n) (t : Code) : AtCode F K H e a p i t := by
  induction t generalizing Γ a p with
  | var | con =>
    obtain ⟨l,s⟩ := settled F K e
    refine ⟨l,?_⟩
    intro k le hk c eq g
    cases g with
    | stop h m no => exact .stop (keep_head (s _ le hk) h) m no
    | left | right | body => cases eq
  | app u f x ihf ihx =>
    obtain ⟨l,s⟩ := settled F K e
    obtain ⟨r,sf⟩ := ihf e (u ⇒ a) p
    obtain ⟨j,sx⟩ := ihx e u p
    refine ⟨max l (max r j),?_⟩
    intro k le hk c eq g
    obtain ⟨h₀,h₁⟩ := Nat.max_le.mp le
    obtain ⟨h₂,h₃⟩ := Nat.max_le.mp h₁
    cases g with
    | stop h m no => exact .stop (keep_head (s _ h₀ hk) h) m no
    | left z =>
      obtain ⟨rfl,lft,_⟩ := Code.app.inj eq
      exact .left (sf _ h₂ hk _ lft z)
    | right z =>
      obtain ⟨rfl,_,rgt⟩ := Code.app.inj eq
      exact .right (sx _ h₃ hk _ rgt z)
    | body => cases eq
  | lam t ih =>
    cases a with
    | atom i' =>
      obtain ⟨l,s⟩ := settled F K e
      refine ⟨l,?_⟩
      intro k le hk c eq g
      cases g with
      | stop h m no => exact .stop (keep_head (s _ le hk) h) m no
      | left | right => cases eq
    | arr b y =>
      obtain ⟨l,h⟩ := ih (extendAt F b p e) y (fun i => p i + 1)
      refine ⟨l,?_⟩
      intro k le hk c eq g
      cases g with
      | left | right => cases eq
      | body z => exact .body (h _ le hk _ (Code.lam.inj eq) z)

theorem common {c : Letters n} (i : Fin n)
    (g : ∀ k, ∀ hk : n ≤ k, Origin F K (atBudget hk) H e a p c) :
    Origin F K none H e a p c := by
  obtain ⟨l,s⟩ := paths F K H e a p i (c i)
  exact s (max l n) (Nat.le_max_left _ _) (Nat.le_max_right _ _) c rfl (g _ _)

end Matching.CallSource
