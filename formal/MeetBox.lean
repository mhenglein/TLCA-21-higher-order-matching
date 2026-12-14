import MeetNumeral

/-! A product of coordinates. At a fixed call, successful points
are closed under arbitrary independent choices between two of them.
This permits simultaneous positive identifications of positions even
when every coordinate can change the answer. -/
namespace Matching.Meet

open Rows CallDemand

variable {I J S : Type} {p q m : Nat}

def Mix (x y z : I → S) := ∀ i, x i = y i ∨ x i = z i

def Box (P : (I → S) → Prop) :=
  ∀ x y z, Mix x y z → P y → P z → P x

def Occurs (P : (I → S) → Prop) (i : I) (s : S) :=
  ∃ y, P y ∧ y i = s

theorem paste {P : (I → S) → Prop} (hp : Box P)
    (t : Table I) {x : I → S} (g : P x)
    {y : I → S} (h : ∀ i, Occurs P i (y i)) : P y := by
  have each (l : List I) : ∃ z, P z ∧ ∀ i ∈ l, z i = y i := by
    induction l with
    | nil => exact ⟨x,g,by simp⟩
    | cons a l ih =>
      obtain ⟨u,p,w⟩ := ih
      obtain ⟨v,b,c⟩ := h a
      refine ⟨fun i => if t.eq i a then v i else u i,hp _ v u ?_ b p,?_⟩
      · intro i
        dsimp only
        split <;> simp
      · intro i m
        dsimp only
        split
        · next e => exact ((t.correct _ _).mp e).symm ▸ c
        · next e => exact w _ ((List.mem_cons.mp m).resolve_left (fun r => e ((t.correct _ _).mpr r)))
  obtain ⟨z,p,w⟩ := each t.rows
  exact (show z = y from funext (fun i => w i (t.covers i))) ▸ p

def flags (T : Table J) (A : Table S) : Table (J → S → Bool) :=
  T.fn (A.fn (Table.ofList [false,true] (by intro b; cases b <;> simp)) false) (fun _ => false)

noncomputable def profile (P : J → (I → S) → Prop) (i : I) (j : J) (s : S) :=
  open Classical in decide (Occurs (P j) i s)

theorem copy (P : J → (I → S) → Prop) (hp : ∀ j, Box (P j))
    (T : Table I) (f : I → I) (a : ∀ i, profile P i = profile P (f i)) :
    ∀ j x, P j x → P j (fun i => x (f i)) := by
  classical
  intro j x g
  apply paste (hp j) T g
  intro i
  have b := congrFun (congrFun (a i) j) (x (f i))
  unfold profile at b
  exact of_decide_eq_true (b.trans (decide_eq_true (show Occurs (P j) (f i) (x (f i))
    from ⟨x,g,rfl⟩)))

def Redirect (T : Table I) (i j k : I) := if T.eq k i then j else k

theorem spare (P : J → (I → S) → Prop) (hp : ∀ j, Box (P j))
    (T : Table I) (W : Table J) (A : Table S)
    {l : List I} (nd : l.Nodup) (big : (flags W A).rows.length < l.length) :
    ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧
      ∀ u x, P u x → P u (fun k => x (Redirect T i j k)) := by
  have eq : ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ profile P i = profile P j := by
    apply Classical.byContradiction
    intro no
    have z : (l.map (profile P)).Nodup := List.pairwise_map.mpr
      (List.Pairwise.imp_of_mem (fun u v ne e => no ⟨_,u,_,v,ne,e⟩) nd)
    have w := z.length_le_of_subset (l₂ := (flags W A).rows) (fun _ _ => Table.covers _ _)
    rw [List.length_map] at w
    exact Nat.not_lt_of_ge w big
  obtain ⟨i,u,j,v,ne,e⟩ := eq
  refine ⟨i,u,j,v,ne,copy P hp T (Redirect T i j) ?_⟩
  intro k
  unfold Redirect
  split
  · next r => exact ((T.correct _ _).mp r).symm ▸ e
  · rfl

/-- Choose a bounded collection of representatives within each
group of interchangeable positions. No global support bound is used. -/
theorem collapse (P : J → (I → S) → Prop) (hp : ∀ j, Box (P j))
    (T : Table I) (W : Table J) (A : Table S) {B : Type} (kind : I → B)
    (read : I → Prop) :
    ∃ f : I → I, (∀ i, f (f i) = f i) ∧ (∀ i, kind (f i) = kind i) ∧ (∀ i, read i → read (f i)) ∧
      (∀ j x, P j x → P j (fun i => x (f i))) ∧
      ∀ b (l : List I), l.Nodup → (∀ i ∈ l, kind i = b ∧ f i = i) →
        l.length ≤ (flags W A).rows.length := by
  classical
  let same := fun i k => kind k = kind i ∧ profile P k = profile P i
  let R := fun (b : B) (u : J → S → Bool) (k : I) => kind k = b ∧ profile P k = u
  let get := fun (b : B) (u : J → S → Bool) (p : ∃ k, R b u k) =>
    if q : ∃ k, R b u k ∧ read k then Classical.choose q else Classical.choose p
  let f := fun i => get (kind i) (profile P i) ⟨i,rfl,rfl⟩
  have s (i : I) : same i (f i) ∧ (read i → read (f i)) := by
    unfold f get
    split
    · next q => exact ⟨(Classical.choose_spec q).1,fun _ => (Classical.choose_spec q).2⟩
    · next q => exact ⟨Classical.choose_spec _,fun h => (q ⟨i,⟨rfl,rfl⟩,h⟩).elim⟩
  have unique {i j : I} (e : kind i = kind j) (v : profile P i = profile P j) : f i = f j := by
    unfold f
    congr 1
  refine ⟨f,fun i => unique (s i).1.1 (s i).1.2,fun i => (s i).1.1,fun i => (s i).2,
    copy P hp T f (fun i => (s i).1.2.symm),?_⟩
  intro b l n g
  apply Nat.le_of_not_lt
  intro big
  have a : (l.map (profile P)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ n
    intro i j u v ne e
    have z := (g _ u).1.trans (g _ v).1.symm
    have k := unique z e
    exact ne ((g _ u).2.symm.trans (k.trans (g _ v).2))
  have w := a.length_le_of_subset (l₂ := (flags W A).rows) (fun _ _ => Table.covers _ _)
  rw [List.length_map] at w
  exact Nat.not_lt_of_ge w big

end Matching.Meet
