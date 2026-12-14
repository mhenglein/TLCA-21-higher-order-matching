import MeetBox

/-! Apply the box argument to a derivable value at the original
target. All labels and all selected calls may be considered together
when computing the profiles. -/
namespace Matching.Meet

open Rows CallDemand RootBit

variable {F : Frame} {K : Sig} {d : Nat} {h : 2 ≤ d}
  {a b : Ty} {D : CallCode.Closed} {G : Goal} {I J S : Type}

def Paired (D : CallCode.Closed) (F : Frame) (K : Sig) (h : 2 ≤ d)
    (a : Ty) (X : S → F.Value a) :=
  ∀ u v, Rel D F K h a (X u) (X v) (X u)

theorem passives {X : S → F.Value a} (p : ∀ s, Block.Passive F K h a (X s)) :
    Paired D F K h a X := by
  intro u v
  obtain ⟨e,s,eq⟩ := p u
  obtain ⟨f,t,w⟩ := p v
  rw [eq,w]
  apply (view D F K h _).2 _ _ _ _ (fun _ _ _ _ y => y)
  exact ⟨eq ▸ e,w ▸ f,eq ▸ e⟩

theorem numbers_paired (F : Frame) (K : Sig) (h : 2 ≤ d) (n : Nat) (b : Ty)
    (u v i : Nat) (m : S → Nat) :
    Paired (small n b u v) F K h (Star.N i) (fun s => F.denote (numeral i (m s+1))) :=
  fun _ _ => small_numbers _ _ _ _ _ _ _ _ _ _

variable {w : World F.Base d} {r : (I → S) → Fin w.n}

def Reads (D : CallCode.Closed) (F : Frame) (K : Sig) (h : 2 ≤ d)
    (w : World F.Base d) (r : (I → S) → Fin w.n) :=
  ∀ {b v}, w.given b v →
    (∃ u, Inside F K h b u ∧ ∀ x, v (r x) = u) ∨
    ∃ i X, Paired D F K h b X ∧ ∀ x, v (r x) = X (x i)

theorem mixed (fit : 3 ≤ d) (e : Reads D F K h w r)
    {v : Fin w.n → F.Value a} {k : Bool} (p : Der K F.interp d w a v k)
    {x y z : I → S} (g : Mix x y z) :
    Rel D F K h a (v (r x)) (v (r y)) (v (r z)) := by
  apply along fit p
  intro b t u
  rcases e u with ⟨l,hl,j⟩|⟨i,X,l,j⟩
  · simp only [j]; exact self D fit hl
  · simp only [j]
    rcases g i with k|k
    · rw [k]; exact swap (l _ _)
    · rw [k]; exact l _ _

theorem box (fit : 3 ≤ d) (e : Reads D F K h w r)
    {v : Fin w.n → F.Value a} {k : Bool} (p : Der K F.interp d w a v k)
    {q : Query F a} (u : Valid F K h a q) {c : Code} (t : D.test a.result (CallCode.slot F a q) c) :
    Box (fun x => ask F a (v (r x)) q = some c) :=
  fun _ _ _ g => ask_three fit (mixed fit e p g) u _ t

theorem goal_box (fit : 3 ≤ d) (e : Reads D F K h w r)
    (root : D.test G.out.result G.pos G.code)
    {v : Fin w.n → F.Value G.out} {k : Bool} (p : Der K F.interp d w G.out v k) :
    Box (fun x => Hit F G (v (r x))) :=
  fun _ _ _ g => (view D F K h G.out).1 _ _ _ (mixed fit e p g) _ _ root

theorem ground (fit : 3 ≤ d) {x y z : F.Value a} (p : Rel D F K h a x y z)
    {q : Query F a} (u : Valid F K h a q) :
    Rel D F K h (.atom a.result) (CallHead.ground F a x q)
      (CallHead.ground F a y q) (CallHead.ground F a z q) := by
  induction a with
  | atom => exact p
  | arr _ _ _ ih => exact ih (p.2 _ _ _ (self _ fit u.1)) u.2

theorem selected_box (fit : 3 ≤ d) (e : Reads D F K h w r)
    (root : D.test G.out.result G.pos G.code)
    {v : Fin w.n → F.Value a} {k : Bool} (p : Der K F.interp d w a v k)
    {q : Query F a} (u : Valid F K h a q) {c : Code}
    (t : Down F K h G (.atom a.result) (CallCode.slot F a q) c) :
    Box (fun x => ask F a (v (r x)) q = some c) := by
  obtain ⟨_,H,hh,j⟩ := t
  intro x y z g ey ez
  have s := mixed fit e p g
  have r₀ := ground fit s u
  have k := (view D F K h _).1 _ _ _ ((self D fit hh).2 _ _ _ r₀) _ _ root
  have w₀ (l : I → S) : Hit F G (H (CallHead.ground F a (v (r l)) q)) ↔
      ask F a (v (r l)) q = some c := by
    rw [j]
    exact (congrArg (fun o => o = some c) (CallHead.at_slot _ _)).to_iff
  exact (w₀ x).mp (k ((w₀ y).mpr ey) ((w₀ z).mpr ez))

end Matching.Meet
