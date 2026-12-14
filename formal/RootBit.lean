import StarImage

/-! Select tests by whether an inside continuation can turn them into
one fixed readback test. Use distinct tests on values and on reflected
prefixes. Splitting an application uses the other, actual inside value. -/
namespace Matching.RootBit

open Rows CallDemand

structure Goal where
  out : Ty
  pos : Nat
  code : Code

def target (P : Problem) : Goal := ⟨P.result,0,nf P.rhs⟩

def Hit (F : Frame) (G : Goal) (v : F.Value G.out) :=
  (F.view G.out).down v G.pos = some G.code

variable {F : Frame} {K : Sig} {d i n : Nat} {h : 2 ≤ d}
  {a b t : Ty} {G : Goal} {c f x : Code}

def Occurs (G : Goal) (a : Ty) (n : Nat) (c : Code) :=
  CallCode.Reach G.out.result G.pos G.code a.result n c

def Down (F : Frame) (K : Sig) (h : 2 ≤ d) (G : Goal) (a : Ty) (n : Nat) (c : Code) :=
  Occurs G a n c ∧ ∃ H : F.Value (a ⇒ G.out), Inside F K h (a ⇒ G.out) H ∧
    ∀ z, Hit F G (H z) ↔ (F.view a).down z n = some c

def Up (F : Frame) (K : Sig) (h : 2 ≤ d) (G : Goal) (a : Ty) (n : Nat) (c : Code) :=
  Occurs G a n c ∧ ∃ H : F.Value (a ⇒ G.out), Inside F K h (a ⇒ G.out) H ∧
    ∀ s, Hit F G (H ((F.view a).up s)) ↔ s n = some c

theorem root (F : Frame) (K : Sig) (h : 2 ≤ d) (G : Goal) :
    Down F K h G G.out G.pos G.code :=
  ⟨CallCode.Reach.here,fun z => z,Ceiling.denoted (u := .lam (.var .vz)) (by trivial),fun _ => Iff.rfl⟩

theorem fix_right {H : F.Value (b ⇒ t)} {z : F.Value a}
    (p : Inside F K h (b ⇒ t) H) (q : Inside F K h a z) :
    Inside F K h ((a ⇒ b) ⇒ t) (fun g => H (g z)) := by
  let u : Tm [] ((b ⇒ t) ⇒ a ⇒ (a ⇒ b) ⇒ t) :=
    .lam (.lam (.lam (.app (.var (.vs (.vs .vz))) (.app (.var .vz) (.var (.vs .vz))))))
  exact inside_app (inside_app (Ceiling.denoted (u := u) ⟨trivial,trivial,trivial⟩) p) q

theorem fix_left {H : F.Value (b ⇒ t)} {g : F.Value (a ⇒ b)}
    (p : Inside F K h (b ⇒ t) H) (q : Inside F K h (a ⇒ b) g) :
    Inside F K h (a ⇒ t) (fun z => H (g z)) := by
  let u : Tm [] ((b ⇒ t) ⇒ (a ⇒ b) ⇒ a ⇒ t) :=
    .lam (.lam (.lam (.app (.var (.vs (.vs .vz))) (.app (.var (.vs .vz)) (.var .vz)))))
  exact inside_app (inside_app (Ceiling.denoted (u := u) ⟨trivial,trivial,trivial⟩) p) q

theorem body (u : Down F K h G (a ⇒ b) n (.lam c)) :
    Down F K h G b (n+1) c := by
  obtain ⟨path,H,p,e⟩ := u
  have g : Inside F K h (b ⇒ a ⇒ b) (fun z _ => z) :=
    Ceiling.denoted (u := .lam (.lam (.var (.vs .vz)))) (by trivial)
  refine ⟨CallCode.Reach.body path,_,fix_left p g,?_⟩
  intro z
  refine (e (fun _ => z)).trans ?_
  change ((F.view b).down z (n+1)).map Code.lam = some (.lam c) ↔ _
  cases (F.view b).down z (n+1) <;> simp

theorem base (u : Down F K h G (.atom i) n c) (pos : n < F.limit) (mem : c ∈ F.pool) :
    Up F K h G (.atom i) n c := by
  obtain ⟨path,H,p,e⟩ := u
  refine ⟨path,H,p,?_⟩
  intro s
  rw [e]
  exact (F.clipped s n c).trans ⟨fun q => q.2.1,fun q => ⟨pos,q,mem⟩⟩

theorem left (u : Up F K h G b n (.app a f x)) {z : F.Value a}
    (q : Inside F K h a z) (ok : (F.view a).down z n = some x) :
    Up F K h G (a ⇒ b) n f := by
  obtain ⟨path,H,p,e⟩ := u
  refine ⟨CallCode.Reach.left path,_,fix_right p q,?_⟩
  intro s
  change Hit F G (H ((F.view b).up (fun j => Frame.combine a (s j) ((F.view a).down z j)))) ↔ _
  rw [e,ok]
  cases s n <;> simp [Frame.combine]

theorem right (u : Up F K h G b n (.app a f x)) {s : Frame.PartialCode}
    (q : Inside F K h (a ⇒ b) ((F.view (a ⇒ b)).up s)) (ok : s n = some f) :
    Down F K h G a n x := by
  obtain ⟨path,H,p,e⟩ := u
  refine ⟨CallCode.Reach.right path,_,fix_left p q,?_⟩
  intro z
  change Hit F G (H ((F.view b).up (fun j => Frame.combine a (s j) ((F.view a).down z j)))) ↔ _
  rw [e,ok]
  cases (F.view a).down z n <;> simp [Frame.combine]

end Matching.RootBit
