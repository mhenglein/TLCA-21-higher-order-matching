import OneWorld

/-!
Encode all palette worlds of one row budget in one relation.
The code is used for the proof that a proposal exists. The actual
stage enumerates proposals directly, without choosing representatives.
-/
namespace Matching.Packing

open Rows OneWorld

variable {P : Problem} {b k : Nat} {a : Ty}

abbrev Block (P : Problem) (b : Nat) :=
  {w : World (frame P.rhs).Base b // ∀ {a x}, w.given a x → a ∈ P.palette}

abbrev Seat (P : Problem) (b : Nat) := Σ w : Block P b, Fin w.val.n

abbrev Key (P : Problem) (b : Nat) :=
  Σ n : Point b, Σ a : {t // t ∈ P.palette}, Fin n.val → (frame P.rhs).Value a.val

noncomputable def keys (P : Problem) (b : Nat) : Table (Key P b) := by
  classical
  let F := frame P.rhs
  let T := fun (n : Point b) (a : {t // t ∈ P.palette}) =>
    (Table.ofList (List.finRange n.val) List.mem_finRange).fn (F.table a.val) (F.interp a.val 0)
  refine Table.ofList ((points b).rows.flatMap fun n =>
    P.palette.attach.flatMap fun a => (T n a).rows.map fun v => ⟨n,a,v⟩) ?_
  rintro ⟨n,a,v⟩
  exact List.mem_flatMap.mpr ⟨n,Table.covers _ _,List.mem_flatMap.mpr ⟨a,
    List.mem_attach _ _,List.mem_map.mpr ⟨v,Table.covers _ _,rfl⟩⟩⟩

abbrev Label (P : Problem) (b : Nat) := Point b × Point b × (Key P b → Bool)

noncomputable def code (s : Seat P b) : Label P b := by
  classical
  let w := s.fst.val
  exact (⟨w.n,Nat.lt_succ_of_le w.small⟩,
    ⟨s.snd.val,Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt s.snd.isLt) w.small)⟩,
    fun t => if h : t.fst.val = w.n then
      decide (w.given t.snd.fst.val (fun j => t.snd.snd (Fin.cast h.symm j))) else false)

theorem code_inj (x y : Seat P b) (h : code x = code y) : x = y := by
  classical
  rcases x with ⟨⟨⟨n,l,g⟩,pg⟩,i⟩
  rcases y with ⟨⟨⟨m,u,f⟩,pf⟩,j⟩
  have e : n = m := congrArg (fun c => c.1.val) h
  subst m
  have ij : i = j := Fin.ext (congrArg (fun c => c.2.1.val) h)
  subst j
  have eq : g = f := by
    funext a v
    by_cases ha : a ∈ P.palette
    · let key : Key P b := ⟨⟨n,Nat.lt_succ_of_le l⟩,⟨a,ha⟩,v⟩
      have p := congrArg (fun c => c.2.2 key) h
      simpa [code,key] using p
    · exact propext ⟨fun p => (ha (pg p)).elim,fun p => (ha (pf p)).elim⟩
  subst f
  rfl

structure Layout (P : Problem) (b k : Nat) where
  tag : Seat P b → Point k
  unique : ∀ x y, tag x = tag y → x = y

theorem layout (P : Problem) (b : Nat) : ∃ k, Nonempty (Layout P b k) := by
  classical
  let T := (points b).product ((points b).product ((keys P b).fn bits true))
  let tag (s : Seat P b) : Point T.rows.length :=
    ⟨_,Nat.lt_succ_of_lt (List.idxOf_lt_length_of_mem (T.covers (code s)))⟩
  refine ⟨_,⟨⟨tag,?_⟩⟩⟩
  intro x y h
  have e : T.rows.idxOf (code x) = T.rows.idxOf (code y) := congrArg Fin.val h
  apply code_inj
  rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem (T.covers (code x))),
      ← List.getElem_idxOf (List.idxOf_lt_length_of_mem (T.covers (code y)))]
  simp only [e]


variable (L : Layout P b k)

def slice {X : Type} (v : Point k → X) (w : Block P b) (i : Fin w.val.n) :=
  v (L.tag ⟨w,i⟩)

/-- Assemble any permitted block at one destination. Use the supplied
default on other blocks and ignore positions unused by the layout. -/
theorem patch {X : Type} (x : X) (R : ∀ w : Block P b, (Fin w.val.n → X) → Prop)
    (d : ∀ w, ∃ v, R w v) (z : Block P b) (u : Fin z.val.n → X) (hu : R z u) :
    ∃ v : Point k → X, (∀ w, R w (slice L v w)) ∧ slice L v z = u := by
  classical
  let f (w : Block P b) : Fin w.val.n → X :=
    if h : z = w then h ▸ u else Classical.choose (d w)
  let v (j : Point k) : X :=
    if h : ∃ s, L.tag s = j then
      f (Classical.choose h).fst (Classical.choose h).snd else x
  have e (w) : slice L v w = f w := by
    funext i
    have h : ∃ s, L.tag s = L.tag ⟨w,i⟩ := ⟨_,rfl⟩
    simp only [slice,v,dite_eq_left h]
    exact congrArg (fun s : Seat P b => f s.fst s.snd) (L.unique _ _ (Classical.choose_spec h))
  refine ⟨v,fun w => ?_,by rw [e]; simp [f]⟩
  rw [e]
  by_cases h : z = w
  · subst w
    simpa [f] using hu
  · simpa [f,h] using Classical.choose_spec (d w)

def source (z : Block P b) (v : Fin z.val.n → Point k) :=
  ∃ (w : Block P b) (r : Fin z.val.n → Fin w.val.n),
    Maps w.val z.val r ∧ ∀ i, v i = L.tag ⟨w,r i⟩

def legal (s : Move k) := ∀ z, source L z (slice L s z)

theorem identity : legal L id :=
  fun z => ⟨z,id,fun g => g, fun _ => rfl⟩

theorem compose {s t : Move k} (hs : legal L s) (ht : legal L t) :
    legal L (fun j => s (t j)) := by
  intro z
  obtain ⟨y,r,hr,er⟩ := ht z
  obtain ⟨w,u,hu,eu⟩ := hs y
  refine ⟨w,fun j => u (r j),fun g => hr (hu g),fun i => ?_⟩
  exact (congrArg s (er i)).trans (eu (r i))

theorem realize (w z : Block P b) (r : Fin z.val.n → Fin w.val.n)
    (hr : Maps w.val z.val r) :
    ∃ s, legal L s ∧ ∀ i, s (L.tag ⟨z,i⟩) = L.tag ⟨w,r i⟩ := by
  obtain ⟨s,h,e⟩ := patch L 0 (source L) (fun t => ⟨_,identity L t⟩)
    z (fun i => L.tag ⟨w,r i⟩) ⟨w,r,hr,fun _ => rfl⟩
  exact ⟨s,h,fun i => congrFun e i⟩

def good (w : Block P b) (a : Ty) (x : Fin w.val.n → (frame P.rhs).Value a) :=
  Der P.alphabet (frame P.rhs).interp b w.val a x true

def every (a : Ty) (v : Point k → (frame P.rhs).Value a) :=
  ∀ w, good w a (slice L v w)

noncomputable def seed : Seed (frame P.rhs) k := by
  classical
  exact ⟨fun s => decide (legal L s),fun i v => decide (every L (.atom i) v)⟩

theorem act (s : Move k) : (seed L).act s = true ↔ legal L s := by
  classical
  simp [seed]

theorem accepted (i : Nat) (h : i ∈ OneWorld.atoms P) (v : Tape (frame P.rhs) k) :
    accepts (seed L) P i v = true ↔ every L (.atom i) v := by
  classical
  simp [accepts,h,seed]

theorem stable {s : Move k} {v : Point k → (frame P.rhs).Value a}
    (hs : legal L s) (hv : every L a v) : every L a (fun i => v (s i)) := by
  intro z
  obtain ⟨w,r,hr,e⟩ := hs z
  have d := reindex (hv w) r hr
  have q : slice L (fun i => v (s i)) z = fun j => slice L v w (r j) :=
    funext fun j => congrArg v (e j)
  rw [q]
  exact d


theorem default_column (P : Problem) (b : Nat) (a : Ty) :
    ∃ v : (frame P.rhs).Value a, ∀ w : Block P b, good w a (fun _ => v) := by
  induction a with
  | atom i => exact ⟨_,fun _ => Der.base (Der.con (.inr ⟨i,rfl,rfl⟩))⟩
  | arr a c _ ih =>
    obtain ⟨v,h⟩ := ih
    refine ⟨fun _ => v,fun w => ?_⟩
    apply Der.lam
    intro m hm r u
    exact reindex (h w) r (z := w.val.add hm r u) (fun p => Extra.old p)

def extendBlock (w : Block P b) {m : Nat} (hm : m ≤ b)
    (r : Fin m → Fin w.val.n) (ha : a ∈ P.palette)
    (u : Fin m → (frame P.rhs).Value a) : Block P b := by
  refine ⟨w.val.add hm r u,?_⟩
  intro c x g
  cases g with
  | old h => exact w.property h
  | fresh => exact ha

theorem lifted (a : Ty) (ha : a ∈ P.palette) (v : Point k → (frame P.rhs).Value a) :
    holds (seed L) P a v = true ↔ every L a v := by
  induction a with
  | atom i =>
    exact accepted L i (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,ha,rfl⟩)) v
  | arr a c ia ic =>
    obtain ⟨ma,mc⟩ := palette_closed ha
    rw [holds]
    simp only [OneWorld.all,imp,act,ia ma,ic mc]
    constructor
    · intro h w
      apply Der.lam
      intro m hm r u
      let z := extendBlock w hm r ma u
      have hr : Maps w.val z.val r := fun p => Extra.old p
      obtain ⟨s,hs,es⟩ := realize L w z r hr
      obtain ⟨d,hd⟩ := default_column P b a
      have g : good z a u := canonical_iff.mpr
        ((reflect_reify _ _ _ a).1 _ _ (.var Extra.fresh))
      obtain ⟨x,hx,ex⟩ := patch L d (fun t => good t a) (fun t => ⟨_,hd t⟩) z u g
      have hv := h s hs x hx z
      have e : slice L (fun i => v (s i) (x i)) z =
          fun j => slice L v w (r j) (u j) := by
        funext j
        change v (s (L.tag ⟨z,j⟩)) (slice L x z j) = _
        rw [es j,ex]
        rfl
      rw [e] at hv
      exact hv
    · intro h s hs x hx z
      exact application (stable L hs h z) (hx z)

theorem valid_seed : valid (seed L) P = true := by
  simp only [valid,monoid,Bool.and_eq_true,OneWorld.all,imp,act]
  simp only [List.all_eq_true]
  refine ⟨⟨identity L,fun _ h _ g => compose L h g⟩,?_,?_⟩
  · intro i hi
    simp only [fixed,Bool.and_eq_true,OneWorld.all,imp,act]
    refine ⟨(accepted L i hi _).mpr (fun _ => Der.base (.con (.inr ⟨i,rfl,rfl⟩))),?_⟩
    intro s hs x hx
    exact (accepted L i hi _).mpr (stable L hs ((accepted L i hi x).mp hx))
  · intro g hg
    have m : g.1 ∈ P.palette := List.mem_flatMap.mpr
      ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨g,hg,rfl⟩),Ty.mem_pieces _⟩
    exact (lifted L g.1 m _).mpr fun w =>
      canonical_iff.mpr (constants _ _ _ (.inl hg) w.val)


theorem pack_iff (hb : 1 ≤ b) :
    retained P (seed L) = true ↔
    ∃ e : Assignment (frame P.rhs).Base P.unknowns, Reads P e ∧ Retains P hb e := by
  rw [retained_iff (valid_seed L)]
  constructor
  · rintro ⟨e,r,h⟩
    refine ⟨e,r,?_⟩
    intro a x
    have ha : a ∈ P.palette := List.mem_flatMap.mpr
      ⟨a,List.mem_append_left _ x.mem,a.mem_pieces⟩
    let w : Block P b := ⟨root _ hb,fun g => False.elim g⟩
    exact (lifted L a ha (fun _ => e x)).mp
      ((lift_iff (valid_seed L) _ _).mpr (h x ())) w
  · rintro ⟨e,r,h⟩
    refine ⟨e,r,?_⟩
    intro a x t
    cases t
    apply (lift_iff (valid_seed L) _ _).mp
    have ha : a ∈ P.palette := List.mem_flatMap.mpr
      ⟨a,List.mem_append_left _ x.mem,a.mem_pieces⟩
    exact (lifted L a ha _).mpr fun w =>
      reindex (h x) (fun _ => (0 : Fin 1)) (z := w.val) (fun g => False.elim g)

theorem rejection (P : Problem) :
    (∃ k, refutes P k = true) ↔ ∃ b, ∃ hb : 1 ≤ b,
      ¬ ∃ e : Assignment (frame P.rhs).Base P.unknowns, Reads P e ∧ Retains P hb e := by
  constructor
  · rintro ⟨k,g⟩
    exact ⟨_,Nat.succ_pos k,excludes_budget g⟩
  · rintro ⟨b,hb,g⟩
    obtain ⟨k,⟨M⟩⟩ := layout P b
    exact ⟨k,refutes_iff.mpr ⟨seed M,valid_seed M,
      Bool.eq_false_iff.mpr fun h => g ((pack_iff M hb).mp h)⟩⟩

theorem stop_at_some_stage (P : Problem) :
    (∃ k r, stage P k = some r) ↔
      ((∀ b, ∀ hb : 1 ≤ b, ∃ e : Assignment (frame P.rhs).Base P.unknowns,
        Reads P e ∧ Retains P hb e) → Solvable P) := by
  classical
  rw [stops_iff]
  constructor
  · rintro (s | ⟨k,h⟩) g
    · exact s
    · obtain ⟨b,hb,noTuple⟩ := (rejection P).mp ⟨k,refutes_iff.mpr h⟩
      exact (noTuple (g b hb)).elim
  · intro h
    by_cases g : ∃ k, refutes P k = true
    · obtain ⟨k,r⟩ := g
      exact .inr ⟨k,refutes_iff.mp r⟩
    · apply Or.inl
      apply h
      intro b hb
      exact Classical.byContradiction fun n => g ((rejection P).mpr ⟨b,hb,n⟩)

end Matching.Packing
