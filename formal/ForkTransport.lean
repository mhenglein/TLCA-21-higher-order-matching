import Fork

/-! Use the same valid call and the same selected code on every retained
row. At a reflected head it suffices to preserve quotation. At an
ordinary head the continuation on the argument has smaller input order. -/
namespace Matching.Fork

open Rows CallDemand RootBit

variable {F : Frame} {K : Sig} {d : Nat} {h : 2 ≤ d} {G : Goal}
  {a b : Ty} {t : Test F K h G}

def Common (t : Test F K h G) (a : Ty) (x : Fin t.w.n → F.Value a) :=
  ∀ q, Valid F K h a q → ∀ c, Down F K h G (.atom a.result) (CallCode.slot F a q) c →
    Accept t (fun i => ask F a (x i) q = some c)

def Through (t : Test F K h G) (a : Ty) :=
  ∀ x, Avail t a x → Common t a x →
    ∀ H : F.Value (a ⇒ G.out), Inside F K h (a ⇒ G.out) H →
      Accept t (fun i => Hit F G (H (x i)))

def Quoted (t : Test F K h G) (a : Ty) (x : Fin t.w.n → F.Value a) :=
  ∀ n c, Down F K h G a n c →
    Accept t (fun i => (F.view a).down (x i) n = some c)

def Reflected (t : Test F K h G) (a : Ty) (x : Fin t.w.n → F.Value a) :=
  ∃ s : Fin t.w.n → Frame.PartialCode, (∀ i, x i = (F.view a).up (s i)) ∧
    ∀ n c, Up F K h G a n c → Accept t (fun i => s i n = some c)

theorem constant (t : Test F K h G) (a : Ty) (x : F.Value a) :
    Common t a (fun _ => x) := fun _ _ _ _ p => p t.seed t.mem

theorem symbol (t : Test F K h G) (a : Ty) (s : Frame.PartialCode) :
    Reflected t a (fun _ => (F.view a).up s) :=
  ⟨fun _ => s,fun _ => rfl,fun _ _ _ p => p t.seed t.mem⟩

theorem quote {x : Fin t.w.n → F.Value a} (p : Common t a x) : Quoted t a x := by
  intro n c u e
  have ok := e t.seed t.mem
  obtain ⟨z,r,f⟩ := opening u ok
  exact (f _).mpr (p _ (initial K h ok).1 z r (fun i k => (f _).mp (e i k)))

theorem ground {j : Nat} {x : Fin t.w.n → F.Value (.atom j)}
    (p : Reflected t (.atom j) x) : Common t (.atom j) x := by
  obtain ⟨s,r,g⟩ := p
  intro n _ c u e
  change Nat at n
  change F.read (x t.neg) n = some c
  have ok (i) (k : t.keep i) : n < F.limit ∧ s i n = some c ∧ c ∈ F.pool := by
    have eq : F.read (x i) n = some c := e i k
    rw [r i] at eq
    exact (F.clipped (s i) n c).mp eq
  obtain ⟨l,_,m⟩ := ok t.seed t.mem
  rw [r t.neg]
  exact (F.clipped (s t.neg) n c).mpr ⟨l,g n c (base u l m) (fun i k => (ok i k).2.1),m⟩

theorem reflected_app {f : Fin t.w.n → F.Value (a ⇒ b)} {x : Fin t.w.n → F.Value a}
    (v : Avail t (a ⇒ b) f) (w : Avail t a x)
    (p : Reflected t (a ⇒ b) f) (q : Quoted t a x) :
    Reflected t b (fun i => f i (x i)) := by
  obtain ⟨s,r,g⟩ := p
  refine ⟨fun i n => Frame.combine a (s i n) ((F.view a).down (x i) n),
    fun i => congrArg (fun y : F.Value (a ⇒ b) => y (x i)) (r i),?_⟩
  intro n c u e
  have ok := e t.seed t.mem
  dsimp only at ok ⊢
  cases hs : s t.seed n with
  | none => rw [hs] at ok; contradiction
  | some z =>
    cases hx : (F.view a).down (x t.seed) n with
    | none => rw [hs,hx] at ok; simp [Frame.combine] at ok
    | some l =>
      rw [hs,hx] at ok
      cases ok
      have vf := point v t.seed
      rw [r t.seed] at vf
      have split (i) (k : t.keep i) :
          s i n = some z ∧ (F.view a).down (x i) n = some l := by
        have hi := e i k
        dsimp only at hi
        cases hf : s i n <;> cases hy : (F.view a).down (x i) n <;>
          simp [Frame.combine,hf,hy] at hi ⊢
        exact hi
      rw [g n z (left u (point w t.seed) hx) (fun i k => (split i k).1),
          q n l (right u vf hs) (fun i k => (split i k).2)]
      rfl

theorem active_app (k : NoFork t) (s : Through t a)
    {f : Fin t.w.n → F.Value (a ⇒ b)} {x : Fin t.w.n → F.Value a}
    (v : Avail t (a ⇒ b) f) (w : Avail t a x)
    (p : Common t (a ⇒ b) f) (q : Common t a x) :
    Common t b (fun i => f i (x i)) := by
  rintro r vr c ⟨path,H,u,e⟩ good
  let L : F.Value (b ⇒ G.out) := fun z => H (CallHead.ground F b z r)
  have hl : Inside F K h (b ⇒ G.out) L := query (G := G) vr u
  have test (z : F.Value b) : Hit F G (L z) ↔ ask F b z r = some c := by
    rw [← CallHead.at_slot]
    exact e _
  have fixedArg : Accept t (fun i => Hit F G (L (f i (x t.seed)))) := by
    intro y
    exact (test _).mpr (p (x t.seed,r) ⟨point w t.seed,vr⟩ c ⟨path,H,u,e⟩
      (fun i m => (test _).mp (y i m)))
  have fixedFun := s _ w q _ (fix_left hl (point v t.seed))
  exact (test _).mp (diagonal k v w hl fixedArg fixedFun
    (fun i m => (test _).mpr (good i m)))

end Matching.Fork
