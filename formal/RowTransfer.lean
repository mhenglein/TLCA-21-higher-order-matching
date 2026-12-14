import RowOrder
import Binders

/-!
A finite test for an upper bound on the row budget. There is one fixed
family L of columns at n rows. It need only provide actual terms above
its constant columns at unknown types. In particular there is no demand
for full semantic equality, or for simultaneous recovery of all columns.
-/
namespace Matching.Rows

variable {d k n : Nat} {a : Ty} {P : Problem} {F : Frame} {K : Sig}

/-- Select rows at a smaller budget. Given columns may themselves be
derived at the new world. Neutral prefixes are reified on the way. -/
theorem transfer {w : World F.Base k} {z : World F.Base d}
    {v : Fin w.n → F.Value a} {q : Bool} (le : d ≤ k)
    (p : Der K F.interp k w a v q) (r : Fin z.n → Fin w.n)
    (g : ∀ {b} {x : Fin w.n → F.Value b}, w.given b x →
      Der K F.interp d z b (fun i => x (r i)) true) :
    Der K F.interp d z a (fun i => v (r i)) true := by
  let R := canonical K F.interp d
  have hc : Respects (enlarge R le) K F.interp := by
    intro b i hi t
    exact (same le R b t _).mpr (constants K F.interp d hi t)
  apply canonical_iff.mpr
  apply (same le R a z _).mp
  apply preserve hc p z r
  intro b x hx
  exact (same le R b z _).mpr (canonical_iff.mp (g hx))

variable {h : 2 ≤ d}

theorem inside_at {w : World F.Base k} {v : Fin w.n → F.Value a} {q : Bool}
    (le : d ≤ k) (p : Der K F.interp k w a v q) (i : Fin w.n)
    (g : ∀ {b} {x : Fin w.n → F.Value b}, w.given b x → Inside F K h b (x i)) :
    Inside F K h a (v i) :=
  transfer (z := probes F h) le p (fun _ => i) (fun hx => g hx)

abbrev Columns (F : Frame) (n : Nat) := ∀ b, (Fin n → F.Value b) → Prop

def Stable (L : Columns F n) (s : Fin n → Fin n) :=
  ∀ {b} {v : Fin n → F.Value b}, L b v → L b (fun i => v (s i))

/-- The abstraction test ranges only over columns inside the smaller
budget at each row. Stable maps may identify any number of positions. -/
structure ClosedAt (P : Problem) (h : 2 ≤ d) (L : Columns F n) : Prop where
  inside : ∀ {a v}, L a v → ∀ i, Inside F P.alphabet h a (v i)
  symbol : ∀ {a i}, a ∈ P.palette → Allowed P.alphabet a i → L a (fun _ => F.interp a i)
  app : ∀ {a b} {f : Fin n → F.Value (a ⇒ b)} {x : Fin n → F.Value a},
    (a ⇒ b) ∈ P.palette → L (a ⇒ b) f → L a x → L b (fun i => f i (x i))
  lam : ∀ {a b} (f : Fin n → F.Value (a ⇒ b)), (a ⇒ b) ∈ P.palette →
    (∀ i, Inside F P.alphabet h (a ⇒ b) (f i)) →
    (∀ s, Stable L s → ∀ x, L a x → L b (fun i => f (s i) (x i))) → L (a ⇒ b) f

variable {L : Columns F n}

/-- Give long goals their palette type, and neutral prefixes only their
result atom. All the premises selected at a lambda have exactly n rows. -/
theorem covered {w : World F.Base k} {v : Fin w.n → F.Value a} {q : Bool}
    (le : d ≤ k) (fit : n ≤ k) (c : ClosedAt P h L)
    (p : Der P.alphabet F.interp k w a v q) (r : Fin n → Fin w.n)
    (g : ∀ {b} {x : Fin w.n → F.Value b}, w.given b x →
      b ∈ P.palette ∧ L b (fun i => x (r i))) :
    (if q then a else Ty.atom a.result) ∈ P.palette →
      a ∈ P.palette ∧ L a (fun i => v (r i)) := by
  induction p with
  | var hx => exact fun _ => g hx
  | con hc =>
    intro m
    have t := palette_symbol (P := P) hc m
    exact ⟨t,c.symbol t hc⟩
  | app _ _ ihf ihx =>
    intro m
    obtain ⟨t,y⟩ := ihf r g m
    have sub := palette_closed t
    exact ⟨sub.2,c.app t y (ihx r g sub.1).2⟩
  | base _ ih => exact ih r g
  | @lam w a b f l ih =>
    intro m
    have sub := palette_closed (P := P) (a := a) (b := b) m
    refine ⟨m,c.lam _ m ?_ ?_⟩
    · intro i
      exact inside_at le (Der.lam l) (r i) (fun hx => c.inside (g hx).2 i)
    · intro s hs x hx
      refine (ih fit (fun i => r (s i)) x id ?_ sub.2).2
      intro z y hy
      cases hy with
      | old e => exact ⟨(g e).1,hs (g e).2⟩
      | fresh => exact ⟨sub.1,hx⟩

/-- Closing needs only an upper representative for each retained
constant column, separately for each unknown. -/
def Recovery (P : Problem) (h : 2 ≤ d) (L : Columns (frame P.rhs) n) :=
  ∀ {a}, a ∈ P.unknowns → ∀ v, L a (fun _ => v) →
    ∃ t : Tm [] a, Below (frame P.rhs) P.alphabet h a v ((frame P.rhs).denote t)

theorem pack_above {Γ : Ctx} (e : Assignment F.Base Γ)
    (p : ∀ {a} (x : Var Γ a), ∃ t : Tm [] a, Below F K h a (e x) (F.denote t)) :
    ∃ σ : Sub Γ [], ∀ {a} (x : Var Γ a), Below F K h a (e x) (F.denote (σ x)) := by
  induction Γ with
  | nil =>
    refine ⟨empty,?_⟩
    intro a x
    cases x
  | cons b Γ ih =>
    obtain ⟨t,u⟩ := p .vz
    obtain ⟨σ,g⟩ := ih (fun y => e (.vs y)) (fun x => p (.vs x))
    refine ⟨push t σ,?_⟩
    intro a x
    cases x with
    | vz => exact u
    | vs y => exact g y

theorem sufficient {L : Columns (frame P.rhs) n} {hk : 1 ≤ k}
    (le : d ≤ k) (fit : n ≤ k) (c : ClosedAt P h L) (recov : Recovery P h L) :
    Solvable P ↔ ∃ e : Assignment (frame P.rhs).Base P.unknowns, Reads P e ∧ Retains P hk e := by
  constructor
  · intro sol
    obtain ⟨e,win,all⟩ := simultaneous sol
    exact ⟨e,read_of_win win,all k hk⟩
  · rintro ⟨e,read,pass⟩
    have comp : ∀ {a} (x : Var P.unknowns a), ∃ t : Tm [] a,
        Below (frame P.rhs) P.alphabet h a (e x) ((frame P.rhs).denote t) := by
      intro a x
      have m : a ∈ P.palette := List.mem_flatMap.mpr
        ⟨a,List.mem_append_left _ x.mem,Ty.mem_pieces a⟩
      apply recov x.mem
      exact (covered le fit c (pass x) (fun _ => (0 : Fin 1))
        (fun {_ _} g => False.elim g) m).2
    obtain ⟨σ,p⟩ := pack_above e comp
    exact ⟨σ,realize read σ p⟩

end Matching.Rows
