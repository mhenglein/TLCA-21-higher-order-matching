import RelayApply

/-! On an open plan the visible head can also come from one of
the enclosing ground variables. When it does, the entire value is
that variable's value. -/
namespace Matching.Relay

open Profile (Callback)

def Inside (l : Path) (z : Cell) (j : Ink) :=
  ∀ v, z.1 = some v → ∃ r, j = mark (l ++ r) v.first

def Here (e : Nat → Cell) (x : Cell) := ∃ j, x = e j

def Seen (z : Cell) (l : Path) (e : Nat → Cell) (x : Cell) :=
  ∀ c, x.1 = some c → Here e x ∨ Inside l z c.first

variable {i k : Nat} {w : Image (Callback i k)} {l : Path} {p : Paint} {e : Nat → Cell}

theorem up_one {z : Cell} {j : Ink} {a : Nat} (h : Inside (child l a) z j) :
    Inside l z j := by
  intro v t
  obtain ⟨r,m⟩ := h v t
  exact ⟨a :: r,by simpa [child] using m⟩

theorem ancestors {x y : Cell} {d : Nat} (q : Here (put e d x) y) : y = x ∨ Here e y := by
  obtain ⟨j,rfl⟩ := q
  by_cases a : j = d
  · exact .inl (ite_eq_left a)
  · exact .inr ⟨j,ite_eq_right a⟩

theorem seen (h : Real (Callback i k) w) (p : Paint) (t : Plan) (l : Path) (d : Nat)
    (e : Nat → Cell) : Seen (once i k (w p)) l e (visit (copies w p) t l d e) := by
  induction t generalizing l d e with
  | dead => intro _ e; cases e
  | param j => exact fun _ _ => .inl ⟨j,rfl⟩
  | call b ih =>
    let z := once i k (w p)
    let g := kids (copies w p) b l d e
    have r : Root (Inside l z) (Here e)
        (feed i k (copies w p l) g) (once i k (copies w p l)) := by
      apply feed_rel (Root.same _ _ h (mark l ∘ p))
      intro j
      apply Root.input
      intro x c q
      unfold g at q ⊢
      rw [at_kid] at q ⊢
      rcases ih j (child l j) (d+1) _ c q with f | f
      · exact (ancestors f).imp_right Or.inr
      · exact .inr (.inl (up_one f))
    rw [at_call]
    intro c q
    by_cases a : Here e (feed i k (copies w p l) g)
    · exact .inl a
    right
    intro v y
    have g' : (once i k (w (mark l ∘ p))).1.map Print.wash = some v :=
      (congrArg Prod.fst (once_wash h p l)).trans y
    obtain ⟨f,b',_⟩ := Option.map_eq_some_iff.mp g'
    rcases r _ _ q b' with u | u | u
    · exact ⟨[],by rw [List.append_nil,u,once_stamp h p l _ _ b' y]⟩
    · exact u v y
    · exact False.elim (a u)

theorem local_head (h : Real (Callback i k) w) (p : Paint)
    (b : Nat → Plan) (l : Path) (d j : Nat) (x : Cell) (c : Print)
    (q : (unary (kids (copies w p) b l d clearEnv j) x).1 = some c) :
    unary (kids (copies w p) b l d clearEnv j) x = x ∨
      Inside (child l j) (once i k (w p)) c.first := by
  rw [at_kid] at q ⊢
  rcases seen h p _ _ _ _ c q with y | y
  · rcases ancestors y with r | ⟨_,r⟩
    · exact .inl r
    · rw [r] at q; cases q
  · exact .inr y

end Matching.Relay
