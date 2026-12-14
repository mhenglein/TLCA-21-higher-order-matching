import BlockGrowth

/-! Locality at an arbitrary subtree-closed set of codes.
The relation refines the two-row construction in RowOrder. Only
successes whose codes were selected must persist. -/
namespace Matching.CallCode

open Rows CallDemand

def slot (F : Frame) : (a : Ty) → Query F a → Nat
  | .atom _, n => n
  | .arr _ b, p => slot F b p.2

structure Closed where
  test : Nat → Nat → Code → Prop
  body : ∀ {i n b}, test i n (.lam b) → test i (n+1) b
  parts : ∀ {i n a f x}, test i n (.app a f x) → test i n f ∧ test a.result n x

/-- Follow the actual code tree, advancing the slot only under a
lambda and changing the result atom only in an argument. -/
inductive Reach (i n : Nat) (t : Code) : Nat → Nat → Code → Prop
  | here : Reach i n t i n t
  | body {j k : Nat} {b : Code} : Reach i n t j k (.lam b) → Reach i n t j (k+1) b
  | left {j k : Nat} {a : Ty} {f x : Code} : Reach i n t j k (.app a f x) → Reach i n t j k f
  | right {j k : Nat} {a : Ty} {f x : Code} : Reach i n t j k (.app a f x) → Reach i n t a.result k x

def focus (i n : Nat) (c : Code) : Closed where
  test := Reach i n c
  body := Reach.body
  parts := fun p => ⟨.left p,.right p⟩

theorem path {i n j k : Nat} {t z : Code} (p : Reach i n t j k z) :
    z ∈ t.parts ∧ (j = i ∧ k = n ∧ z = t ∨ z.parts.length < t.parts.length) := by
  induction p with
  | here => exact ⟨Code.held _,Or.inl ⟨rfl,rfl,rfl⟩⟩
  | @body j k b _ ih =>
    refine ⟨(subparts ih.1).1 (by simp [Code.parts,b.held]),Or.inr ?_⟩
    rcases ih.2 with ⟨_,_,e⟩ | w
    · rw [← e]; simp [Code.parts]
    · simp only [Code.parts,List.length_cons] at w; omega
  | @left j k a f x _ ih =>
    refine ⟨(subparts ih.1).1 (by simp [Code.parts,f.held]),Or.inr ?_⟩
    rcases ih.2 with ⟨_,_,e⟩ | w
    · rw [← e]; simp only [Code.parts,List.length_cons,List.length_append]; omega
    · simp only [Code.parts,List.length_cons,List.length_append] at w; omega
  | @right j k a f x _ ih =>
    refine ⟨(subparts ih.1).1 (by simp [Code.parts,x.held]),Or.inr ?_⟩
    rcases ih.2 with ⟨_,_,e⟩ | w
    · rw [← e]; simp only [Code.parts,List.length_cons,List.length_append]; omega
    · simp only [Code.parts,List.length_cons,List.length_append] at w; omega

def Carries (D : Closed) (i n : Nat) (x y : Option Code) :=
  ∀ z, D.test i n z → x = some z → y = some z

theorem app (D : Closed) (a : Ty) {i n : Nat} {s t x y : Option Code} (p : Carries D i n s t)
    (q : Carries D a.result n x y) : Carries D i n (Frame.combine a s x) (Frame.combine a t y) := by
  intro z dz e
  cases s with
  | none => cases e
  | some f =>
    cases x with
    | none => cases e
    | some b =>
      cases e
      rw [p f (D.parts dz).1 rfl, q b (D.parts dz).2 rfl]
      rfl

variable {k : Nat} {a : Ty} {F : Frame} {K : Sig} {h : 2 ≤ k} {D : Closed}

def Rel (D : Closed) (F : Frame) (K : Sig) (h : 2 ≤ k) :
    (a : Ty) → F.Value a → F.Value a → Prop
  | .atom i, x, y =>
    Inside F K h (.atom i) x ∧ Inside F K h (.atom i) y ∧
      ∀ n, Carries D i n (F.read x n) (F.read y n)
  | .arr a c, f, g =>
    Inside F K h (a ⇒ c) f ∧ Inside F K h (a ⇒ c) g ∧
      ∀ x y, Rel D F K h a x y → Rel D F K h c (f x) (g y)

theorem entries {x y : F.Value a} (r : Rel D F K h a x y) :
    Inside F K h a x ∧ Inside F K h a y := by
  cases a <;> exact ⟨r.1, r.2.1⟩

theorem view (D : Closed) (F : Frame) (K : Sig) (h : 2 ≤ k) (a : Ty) :
    (∀ x y, Rel D F K h a x y → ∀ n,
      Carries D a.result n ((F.view a).down x n) ((F.view a).down y n)) ∧
    (∀ s t : Frame.PartialCode, Inside F K h a ((F.view a).up s) →
      Inside F K h a ((F.view a).up t) → (∀ n, Carries D a.result n (s n) (t n)) →
        Rel D F K h a ((F.view a).up s) ((F.view a).up t)) := by
  induction a with
  | atom i =>
    constructor
    · exact fun _ _ r => r.2.2
    · intro s t hs ht p
      refine ⟨hs,ht,?_⟩
      intro n z dz e
      obtain ⟨l,q,g⟩ := (F.clipped _ _ _).mp e
      exact (F.clipped _ _ _).mpr ⟨l,p n z dz q,g⟩
  | arr a c ia ic =>
    constructor
    · intro f g r n z dz e
      have hp := probe F K h a n
      have rel := ia.2 _ _ hp hp (fun _ _ _ q => q)
      have v := ic.1 _ _ (r.2.2 _ _ rel) (n+1)
      simp only [Frame.view] at e ⊢
      obtain ⟨b,q,rfl⟩ := Option.map_eq_some_iff.mp e
      exact Option.map_eq_some_iff.mpr ⟨b,v _ (D.body dz) q,rfl⟩
    · intro s t hs ht p
      refine ⟨hs,ht,?_⟩
      intro x y r
      exact ic.2 (fun n => Frame.combine a (s n) ((F.view a).down x n))
        (fun n => Frame.combine a (t n) ((F.view a).down y n))
        (inside_app hs (entries r).1) (inside_app ht (entries r).2)
        (fun n => app D a (p n) (ia.1 x y r n))

theorem along {w : World F.Base k} {v : Fin w.n → F.Value a} {q : Bool}
    (d : Der K F.interp k w a v q) (i j : Fin w.n)
    (p : ∀ {b} {x : Fin w.n → F.Value b}, w.given b x → Rel D F K h b (x i) (x j)) :
    Rel D F K h a (v i) (v j) := by
  induction d with
  | var hx => exact p hx
  | @con _ t l hc =>
    have c := (Rows.sides (constant_below (F := F) (h := h) hc)).1
    exact (view D F K h t).2 (fun _ => some (.con l)) _ c c (fun _ _ _ e => e)
  | app _ _ ihf ihx => exact (ihf i j p).2.2 _ _ (ihx i j p)
  | base _ ih => exact ih i j p
  | @lam w a c f l ih =>
    have hd := Der.lam l
    refine ⟨at_row hd i (fun g => (entries (p g)).1), at_row hd j (fun g => (entries (p g)).2), ?_⟩
    intro x y r
    let s : Fin 2 → Fin w.n := fun n => if n = 0 then i else j
    let u : Fin 2 → F.Value a := fun n => if n = 0 then x else y
    apply ih h s u (0 : Fin 2) (1 : Fin 2)
    intro b v g
    cases g with
    | old e => exact p e
    | fresh => exact r

theorem self (D : Closed) {x : F.Value a} (d : Inside F K h a x) : Rel D F K h a x x := by
  apply along d (0 : Fin 1) (0 : Fin 1)
  rintro b y ⟨n,rfl⟩
  have hp := probe F K h b n
  exact (view D F K h b).2 _ _ hp hp (fun _ _ _ e => e)

theorem trans {x y z : F.Value a} (p : Rel D F K h a x y)
    (r : Rel D F K h a y z) : Rel D F K h a x z := by
  induction a with
  | atom => exact ⟨p.1,r.2.1,fun n w u e => r.2.2 n w u (p.2.2 n w u e)⟩
  | arr a c _ ih =>
    exact ⟨p.1,r.2.1,fun u v e => ih (p.2.2 u v e) (r.2.2 v v (self D (entries e).2))⟩

theorem observations {x y : F.Value a} (p : Rel D F K h a x y)
    {q : Query F a} (g : Valid F K h a q) : Carries D a.result (slot F a q) (ask F a x q) (ask F a y q) := by
  induction a with
  | atom => exact p.2.2 _
  | arr a b _ ih => exact ih (p.2.2 _ _ (self D g.1)) g.2

theorem compare {x y : F.Value a} (hx : Inside F K h a x) (hy : Inside F K h a y)
    (p : ∀ q, Valid F K h a q → Carries D a.result (slot F a q) (ask F a x q) (ask F a y q)) :
    Rel D F K h a x y := by
  induction a with
  | atom i =>
    refine ⟨hx,hy,?_⟩
    intro n
    by_cases z : n < F.limit
    · exact p n z
    · simp [Carries,Frame.read,z]
  | arr a b _ ih =>
    refine ⟨hx,hy,?_⟩
    intro u v e
    have z := (entries e).1
    exact trans (ih (inside_app hx z) (inside_app hy z) (fun q w => p (u,q) ⟨z,w⟩))
      ((self D hy).2.2 u v e)

end Matching.CallCode
