import CallPair

/-! A block fixes the higher input columns. Within every block
each passive position independently ranges over the inside values
obtained by reflection. This includes every inside ground value. -/
namespace Matching.Block

open Rows CallDemand CallSource

variable {P : Problem} {F : Frame} {K : Sig} {Γ U : Ctx} {a : Ty}
  {n m p d : Nat} {h : 2 ≤ d}

def Passive (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty) (x : F.Value a) :=
  Inside F K h a x ∧ ∃ s, x = (F.view a).up s

theorem passive_probe (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty) (n : Nat) :
    Passive F K h a ((F.view a).up (fun _ => some (.var n))) :=
  ⟨probe F K h a n,_,rfl⟩

theorem passive_atom {i : Nat} {x : F.Value (.atom i)} (r : Inside F K h (.atom i) x) :
    Passive F K h (.atom i) x := by
  refine ⟨r,F.read x,?_⟩
  change x = F.clip (F.read x)
  funext j
  simp only [Frame.clip,Frame.read,dite_eq_left j.isLt]
  cases x j with
  | none => rfl
  | some c => simp [c.property]

structure Space (F : Frame) (K : Sig) (h : 2 ≤ d) (U : Ctx) (m p n : Nat) where
  label : Fin n → Fin m
  onto : ∀ g, ∃ i, label i = g
  get : ∀ a, Fin p → Fin n → F.Value a
  valid : ∀ a j i, Passive F K h a (get a j i)
  move : ∀ i g, ∃ l, label l = g ∧ ∀ b j, get b j l = get b j i
  put : ∀ a ∈ U, ∀ j i x, Passive F K h a x →
    ∃ l, label l = label i ∧ get a j l = x ∧
      ∀ b k, (b ≠ a ∨ k ≠ j) → get b k l = get b k i

theorem var_exists (e : a ∈ Γ) : Nonempty (Var Γ a) := by
  induction Γ with
  | nil => cases e
  | cons t l ih =>
    rcases List.mem_cons.mp e with rfl | z
    · exact ⟨.vz⟩
    · obtain ⟨v⟩ := ih z
      exact ⟨.vs v⟩

noncomputable def normalize (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty) (x : F.Value a) :=
  open Classical in
  if Passive F K h a x then x else (F.view a).up (fun _ => some (.var 0))

noncomputable def readAt (F : Frame) (K : Sig) (h : 2 ≤ d)
    (a : Ty) (e : Assignment F.Base U) :=
  normalize F K h a (if r : a ∈ U then e (Classical.choice (var_exists r)) else F.interp a 0)

def table (F : Frame) (U : Ctx) (m p : Nat) :=
  (Table.ofList (List.finRange m) List.mem_finRange).product
    ((Table.ofList (List.finRange p) List.mem_finRange).fn (F.environments U)
      (fun {_} _ => F.interp _ 0))

def overwrite (e : Assignment F.Base U) (x : F.Value a) : Assignment F.Base U :=
  fun {b} i => if r : a = b then r ▸ x else e i

theorem read_set (r : a ∈ U) (e : Assignment F.Base U) {x : F.Value a}
    (g : Passive F K h a x) : readAt F K h a (overwrite e x) = x := by
  classical
  simp [readAt,overwrite,r,normalize,g]

theorem read_other (e : Assignment F.Base U) (x : F.Value a)
    {b : Ty} (z : b ≠ a) : readAt F K h b (overwrite e x) = readAt F K h b e := by
  simp [readAt,overwrite,Ne.symm z]

theorem exists_space (F : Frame) (K : Sig) (h : 2 ≤ d) (U : Ctx) (m p : Nat) :
    Nonempty (Space F K h U m p (table F U m p).rows.length) := by
  classical
  let T := table F U m p
  let l := T.rows.get
  have full (g : Fin m) (u : Fin p → Assignment F.Base U) : ∃ i, l i = (g,u) :=
    List.mem_iff_get.mp (T.covers _)
  refine ⟨⟨fun i => (l i).1,?_,fun a j i => readAt F K h a ((l i).2 j),?_,?_,?_⟩⟩
  · intro g
    obtain ⟨i,q⟩ := full g (fun _ {_} _ => F.interp _ 0)
    exact ⟨i,congrArg Prod.fst q⟩
  · intro a j i
    unfold readAt normalize
    split <;> split <;> first | assumption | exact passive_probe _ _ _ _ _
  · intro i g
    obtain ⟨j,q⟩ := full g (l i).2
    exact ⟨j,congrArg Prod.fst q,by intro b k; rw [q]⟩
  · intro a e j i x g
    obtain ⟨v,q⟩ := full (l i).1
      (fun k {_} i' => if k = j then overwrite ((l i).2 k) x i' else (l i).2 k i')
    refine ⟨v,by rw [q],?_,?_⟩
    · simpa only [q,ite_true] using read_set e ((l i).2 j) g
    intro b k z
    rw [q]
    dsimp only
    by_cases y : k = j
    · simp only [ite_eq_left y]
      exact read_other _ _ (z.resolve_right (fun neq => neq y))
    · simp only [ite_eq_right y]

end Matching.Block
