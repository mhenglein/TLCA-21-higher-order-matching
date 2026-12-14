import CallFocus

/-! Open an inside function on a whole table at once. A head supplied
by a constant or probe can assemble the requested result only from
strictly smaller observations. Otherwise one argument position supplies
the head for the entire table. -/
namespace Matching.CallHead

open Rows CallDemand CallCode

def smaller (c : Code) : Closed where
  test := fun _ _ z => z ∈ c.parts ∧ z.parts.length < c.parts.length
  body := by
    rintro _ _ t ⟨m,v⟩
    refine ⟨(subparts m).1 (by simp [Code.parts,t.held]),?_⟩
    simp only [Code.parts,List.length_cons] at v
    omega
  parts := by
    rintro _ _ _ f x ⟨m,v⟩
    refine ⟨⟨(subparts m).1 (by simp [Code.parts,f.held]),?_⟩,
      ⟨(subparts m).1 (by simp [Code.parts,x.held]),?_⟩⟩ <;>
      simp only [Code.parts,List.length_cons,List.length_append] at v <;> omega

variable {F : Frame} {K : Sig} {d n : Nat} {h : 2 ≤ d} {l : n ≤ d}
  {a b t : Ty} {D : Closed} {c : Code}

inductive Pick : Ty → Ty → Type
  | first {b a : Ty} : Pick b (b ⇒ a)
  | next {b a u : Ty} : Pick b a → Pick b (u ⇒ a)

def get (F : Frame) : {b a : Ty} → Pick b a → Query F a → F.Value b
  | _, _, .first, q => q.1
  | _, _, .next j, q => get F j q.2

theorem pair (j : Pick b a) (q r : Query F a) :
    Pair F a q r b (get F j q) (get F j r) := by
  induction j with
  | first => exact .first
  | next _ ih => exact .next (ih _ _)

def opened (F : Frame) (l : n ≤ d) (a : Ty) (q : Fin n → Query F a) : World F.Base d :=
  ⟨n,l,fun b x => (∃ j : Pick b a, x = fun i => get F j (q i)) ∨
    ∃ z, x = fun _ => (F.view b).up (fun _ => some (.var z))⟩

def ground (F : Frame) : (a : Ty) → F.Value a → Query F a → F.Value (.atom a.result)
  | .atom _, x, _ => x
  | .arr _ a, f, q => ground F a (f q.1) q.2

theorem at_slot (f : F.Value a) (q : Query F a) :
    F.read (ground F a f q) (slot F a q) = ask F a f q := by
  induction a with
  | atom => rfl
  | arr _ _ _ ih => exact ih _ _

theorem supply {w z : World F.Base d} {r : Fin z.n → Fin w.n}
    {v : Fin w.n → F.Value a} (p : Der K F.interp d w a v true)
    (m : Maps w z r) (q : Fin z.n → Query F a)
    (g : ∀ {b} (j : Pick b a), z.given b (fun i => get F j (q i))) :
    Der K F.interp d z (.atom a.result) (fun i => ground F a (v (r i)) (q i)) false := by
  induction a generalizing w with
  | atom i =>
    cases p with
    | base e => exact reindex e r m
  | arr a b _ ih =>
    cases p with
    | lam e =>
      refine ih (w := w.add z.small r (fun i => (q i).1)) (e z.small r (fun i => (q i).1)) (r := id) ?_ (fun i => (q i).2)
        (fun j => g (.next j))
      intro u x f
      cases f with
      | old y => exact m y
      | fresh => exact g .first

theorem open_table {f : F.Value a} (p : Inside F K h a f) (l : n ≤ d)
    (q : Fin n → Query F a) :
    Der K F.interp d (opened F l a q) (.atom a.result) (fun i => ground F a f (q i)) false := by
  refine supply (z := opened F l a q) p (r := fun _ => (0 : Fin 1)) ?_ q (fun j => .inl ⟨j,rfl⟩)
  rintro b x ⟨z,rfl⟩
  exact .inr ⟨z,rfl⟩

def Linked (D : Closed) (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty) (q r : Query F a) :=
  ∀ {b x y}, Pair F a q r b x y → CallCode.Rel D F K h b x y

theorem linked {q r : Query F a} (u : Valid F K h a q) (v : Valid F K h a r)
    (p : Preserves D F K h a q r) : Linked D F K h a q r :=
  fun e => CallCode.compare (valid_inputs u v e).1 (valid_inputs u v e).2 (p e)

theorem parts_linked {q r : Query F a} (u : Valid F K h a q) (v : Valid F K h a r)
    (p : SameParts F K h c a q r) : Linked (smaller c) F K h a q r := by
  apply linked u v
  intro b x y e z vz t ht
  have ne : t ≠ c := by
    intro eq
    exact Nat.lt_irrefl _ (eq ▸ ht.2 : c.parts.length < c.parts.length)
  exact (p e z vz _ ht.1 ne).mp

variable {q : Fin n → Query F a} {i j : Fin n}

theorem links {x : Fin n → F.Value b} (p : Linked D F K h a (q i) (q j))
    (m : (opened F l a q).given b x) : CallCode.Rel D F K h b (x i) (x j) := by
  rcases m with ⟨z,rfl⟩ | ⟨z,rfl⟩
  · exact p (pair z _ _)
  · exact self _ (probe F K h _ z)

theorem valid_row {x : Fin n → F.Value b} {z : Bool}
    (w : Der K F.interp d (opened F l a q) b x z) (p : Valid F K h a (q i)) :
    Inside F K h b (x i) := by
  apply at_row w i
  rintro t y (⟨k,rfl⟩ | ⟨k,rfl⟩)
  · exact (valid_inputs p p (pair k _ _)).1
  · exact probe F K h _ k

inductive Spine (F : Frame) (K : Sig) (l : n ≤ d) (a : Ty) (q : Fin n → Query F a) :
    (b : Ty) → (Fin n → F.Value b) → Prop
  | head {b : Ty} (k : Pick b a) : Spine F K l a q b (fun i => get F k (q i))
  | app {t b : Ty} {f : Fin n → F.Value (t ⇒ b)} {x : Fin n → F.Value t}
      (p : Spine F K l a q (t ⇒ b) f) (u : Der K F.interp d (opened F l a q) t x true) :
      Spine F K l a q b (fun i => f i (x i))

def Rigid (F : Frame) (c : Code) (b : Ty) (x y : F.Value b) :=
  ∃ s t, x = (F.view b).up s ∧ y = (F.view b).up t ∧
    ∀ n, ∀ z ∈ c.parts, s n = some z → t n = some z

theorem part_le {z : Code} (w : z ∈ c.parts) : z.parts.length ≤ c.parts.length := by
  induction c with
  | var | con => simp [Code.parts] at w; subst z; exact Nat.le_refl _
  | lam _ ih =>
    rcases List.mem_cons.mp w with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (ih h)
  | app _ _ _ ih iz =>
    rcases List.mem_cons.mp w with rfl | h
    · exact Nat.le_refl _
    rcases List.mem_append.mp h with e | e
    · simp only [Code.parts,List.length_cons,List.length_append]; have := ih e; omega
    · simp only [Code.parts,List.length_cons,List.length_append]; have := iz e; omega

theorem build {f g : F.Value (t ⇒ b)} {x y : F.Value t}
    (p : Rigid F c (t ⇒ b) f g) (r : CallCode.Rel (smaller c) F K h t x y) :
    Rigid F c b (f x) (g y) := by
  obtain ⟨s,u,rfl,rfl,v⟩ := p
  refine ⟨fun n => Frame.combine t (s n) ((F.view t).down x n),
    fun n => Frame.combine t (u n) ((F.view t).down y n),rfl,rfl,?_⟩
  intro n z m e
  dsimp only at e ⊢
  cases hs : s n with
  | none => rw [hs] at e; contradiction
  | some w =>
    cases hx : (F.view t).down x n with
    | none => rw [hs,hx] at e; contradiction
    | some l =>
      rw [hs,hx] at e
      cases e
      have hw : w ∈ c.parts := (subparts m).1 (by simp [Code.parts,w.held])
      have hl : (smaller c).test t.result n l := by
        refine ⟨(subparts m).1 (by simp [Code.parts,l.held]),?_⟩
        have z := part_le m
        simp only [Code.parts,List.length_cons,List.length_append] at z
        omega
      rw [v n w hw hs,(view _ _ _ _ _).1 x y r n l hl hx]
      rfl

theorem classify {w : World F.Base d} {x : Fin w.n → F.Value b} {mark : Bool}
    (p : Linked (smaller c) F K h a (q i) (q j))
    (z : Der K F.interp d w b x mark) (r : Fin n → Fin w.n)
    (m : Maps w (opened F l a q) r) (neut : mark = false) :
    Spine F K l a q b (fun s => x (r s)) ∨ Rigid F c b (x (r i)) (x (r j)) := by
  induction z with
  | @var w b x g =>
    rcases m g with ⟨k,e⟩ | ⟨k,e⟩
    · exact .inl (e.symm ▸ Spine.head k)
    · have ei : x (r i) = _ := congrFun e i
      have ej : x (r j) = _ := congrFun e j
      exact .inr ⟨_,_,ei,ej,fun _ _ _ w => w⟩
  | @con _ _ k _ => exact .inr ⟨fun _ => some (.con k),_,rfl,rfl,fun _ _ _ e => e⟩
  | app _ z ih _ =>
    have y := reindex (z := opened F l a q) z r m
    rcases ih r m rfl with g | g
    · exact .inl (.app g y)
    · exact .inr (build g (along y i j (links p)))
  | base | lam => contradiction

theorem forced {f : F.Value a} (p : Inside F K h a f)
    (l : n ≤ d) (u : Valid F K h a (q i)) (v : Valid F K h a (q j))
    (s : slot F a (q i) = slot F a (q j)) (e : SameParts F K h c a (q i) (q j))
    (yes : ask F a f (q i) = some c) (no : ask F a f (q j) ≠ some c) :
    Spine F K l a q (.atom a.result) (fun k => ground F a f (q k)) := by
  rcases classify (parts_linked u v e) (open_table p l q) id (l := l) (fun g => g) rfl with z | ⟨r,t,si,sj,w⟩
  · exact z
  apply False.elim
  apply no
  simp only [id_eq] at si sj
  rw [← at_slot,si] at yes
  rw [← at_slot,sj,← s]
  obtain ⟨lt,hc,m⟩ := (F.clipped _ _ _).mp yes
  exact (F.clipped _ _ _).mpr ⟨lt,w _ _ c.held hc,m⟩

theorem table {f : F.Value a} (p : Inside F K h a f) (bad : ¬ Determined F K h a f)
    (l : (queries F a).length ≤ d) :
    Spine F K l a (queries F a).get (.atom a.result)
      (fun k => ground F a f ((queries F a).get k)) := by
  obtain ⟨c,_,r,s,u,v,z,e,w,no,_⟩ := outside p bad
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (listed u)
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (listed v)
  exact forced p l u v z e w no

end Matching.CallHead
