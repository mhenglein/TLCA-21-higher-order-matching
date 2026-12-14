import CallCode

/-! If proper subtree observations cannot determine an output success,
an actual input of the call must lose the same code at the same slot
and with the same result atom. -/
namespace Matching.CallCode

open Rows CallDemand CallSource

variable {k : Nat} {F : Frame} {K : Sig} {h : 2 ≤ k} {a b : Ty}
  {D : Closed} {c : Code} {q r : Query F a}

inductive Pair (F : Frame) : (a : Ty) → Query F a → Query F a →
    (b : Ty) → F.Value b → F.Value b → Prop
  | first {b a : Ty} {p t : Query F (b ⇒ a)} : Pair F (b ⇒ a) p t b p.1 t.1
  | next {b a u : Ty} {x y : F.Value u} {p t : Query F (b ⇒ a)} :
      Pair F a p.2 t.2 u x y → Pair F (b ⇒ a) p t u x y

theorem domain {x y : F.Value b} (m : Pair F a q r b x y) : Domain b a := by
  induction m with
  | first => exact .first
  | next _ ih => exact .later ih

theorem valid_inputs (u : Valid F K h a q) (w : Valid F K h a r)
    {x y : F.Value b} (e : Pair F a q r b x y) :
    Inside F K h b x ∧ Inside F K h b y := by
  induction e with
  | first => exact ⟨u.1,w.1⟩
  | next _ ih => exact ih u.2 w.2

def Preserves (D : Closed) (F : Frame) (K : Sig) (h : 2 ≤ k)
    (a : Ty) (q r : Query F a) :=
  ∀ {b x y}, Pair F a q r b x y → ∀ u, Valid F K h b u →
    Carries D b.result (slot F b u) (ask F b x u) (ask F b y u)

theorem locality {x y : F.Value a} (p : Rel D F K h a x y)
    (u : Valid F K h a q) (w : Valid F K h a r) (z : slot F a q = slot F a r)
    (g : Preserves D F K h a q r) : Carries D a.result (slot F a q) (ask F a x q) (ask F a y r) := by
  induction a with
  | atom i =>
    change q = r at z
    subst r
    exact p.2.2 q
  | arr a b _ ih =>
    have t : Rel D F K h a q.1 r.1 := compare u.1 w.1 (g .first)
    exact ih (p.2.2 _ _ t) u.2 w.2 z (fun e => g (.next e))

def SameParts (F : Frame) (K : Sig) (h : 2 ≤ k) (c : Code) (a : Ty)
    (q r : Query F a) :=
  ∀ {b x y}, Pair F a q r b x y → ∀ u, Valid F K h b u → ∀ z ∈ c.parts, z ≠ c →
    (ask F b x u = some z ↔ ask F b y u = some z)

def Lost (F : Frame) (K : Sig) (h : 2 ≤ k) (c : Code) (a : Ty) (q r : Query F a) :=
  ∃ b, Domain b a ∧ b.result = a.result ∧ ∃ x y, Pair F a q r b x y ∧
    Inside F K h b x ∧ Inside F K h b y ∧ ∃ u, Valid F K h b u ∧
      slot F b u = slot F a q ∧ ask F b x u = some c ∧ ask F b y u ≠ some c

theorem transmit {f : F.Value a} (t : Inside F K h a f)
    (u : Valid F K h a q) (w : Valid F K h a r) (z : slot F a q = slot F a r)
    (g : SameParts F K h c a q r) (hit : ask F a f q = some c) (miss : ask F a f r ≠ some c) :
    Lost F K h c a q r := by
  apply Classical.byContradiction
  intro no
  apply miss
  refine locality (self (focus a.result (slot F a q) c) t) u w z ?_ c Reach.here hit
  intro b x y e s vs l hl good
  obtain ⟨mem,step⟩ := path hl
  rcases step with ⟨atom,sl,rfl⟩ | lt
  · have v := valid_inputs u w e
    exact Classical.byContradiction fun bad => no ⟨_,domain e,atom,x,y,e,v.1,v.2,s,vs,sl,good,bad⟩
  · exact (g e _ vs l mem (by intro eq; rw [eq] at lt; omega)).mp good

def Determined (F : Frame) (K : Sig) (h : 2 ≤ k) (a : Ty) (f : F.Value a) :=
  ∀ c ∈ F.pool, ∀ q r, Valid F K h a q → Valid F K h a r →
    slot F a q = slot F a r → SameParts F K h c a q r →
    ask F a f q = some c → ask F a f r = some c

theorem outside {f : F.Value a} (t : Inside F K h a f)
    (bad : ¬ Determined F K h a f) :
    ∃ c ∈ F.pool, ∃ q r, Valid F K h a q ∧ Valid F K h a r ∧
      slot F a q = slot F a r ∧ SameParts F K h c a q r ∧
      ask F a f q = some c ∧ ask F a f r ≠ some c ∧ Lost F K h c a q r := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro c hc q r u w z g hit
  exact Classical.byContradiction fun miss =>
    no ⟨c,hc,q,r,u,w,z,g,hit,miss,transmit t u w z g hit miss⟩

end Matching.CallCode
