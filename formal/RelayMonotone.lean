import RelayBridge

/-! A closed unary input either gives a fixed successful answer on
blank, or every success uses its input. If it uses that input with
no increase in size then the whole ground value is unchanged. -/
namespace Matching.Relay

abbrev hole : Cell := ⟨none,fun _ => .con 0⟩
abbrev hit (s : Print) (u : Spine) : Cell := ⟨some s,u⟩

def Below (x y : Cell) := ∀ c, x.1 = some c → x = y

theorem below : Bridge Below Below where
  weak := fun h => h
  start := fun _ _ _ => rfl
  more := by
    intro f g x y h p a c e
    change combine f.1 x.1 = some c at e
    cases b : f.1 with
    | none => rw [b] at e; cases e
    | some u =>
      cases k : x.1 with
      | none => rw [b,k] at e; cases e
      | some v => rw [h u b,p v k]
  quote := by
    intro s t u _ h c e
    exact wrap_same (fun n => h n c ((u n).trans e))

def Echo (x : Cell) (i : Print) (f g : Cell) :=
  ∀ c, f.1 = some c → f = g ∨ i.size ≤ c.size ∧ (i.size = c.size → f = x)

def Large (i : Print) (f g : Cell) :=
  ∀ c, f.1 = some c → f = g ∨ i.size ≤ c.size

theorem echo (x : Cell) (i : Print) : Bridge (Echo x i) (Large i) where
  weak := fun h c e => (h c e).imp_right And.left
  start := fun _ _ _ => .inl rfl
  more := by
    intro f g s t h p a c e
    change combine f.1 s.1 = some c at e
    cases b : f.1 with
    | none => rw [b] at e; cases e
    | some u =>
      cases k : s.1 with
      | none => rw [b,k] at e; cases e
      | some v =>
        rw [b,k] at e
        cases e
        rw [Print.size_join]
        have hu := u.pos
        have hv := v.pos
        rcases h _ b with rfl | ⟨l,_⟩
        · rcases p _ k with rfl | q
          · exact .inl rfl
          · right; exact ⟨by omega,by intro; omega⟩
        · right; exact ⟨by omega,by intro; omega⟩
  quote := by
    intro s t u _ h c e
    by_cases l : i.size ≤ c.size
    · exact .inr l
    · exact .inl (wrap_same fun n => (h n _ ((u n).trans e)).resolve_right l)

abbrev unary {i : Nat} (g : Point (Star.U i)) (x : Cell) : Cell := applyAt g x

variable {i : Nat} {f : Image (Star.U i)} {p : Paint} {x : Cell} {c : Print}

theorem erase_or_use (h : Real (Star.U i) f) (e : (unary (f p) x).1 = some c) :
    unary (f p) x = unary (f p) hole ∨
    ∃ u, x.1 = some u ∧ u.size ≤ c.size ∧ (u.size = c.size → unary (f p) x = x) := by
  cases z : x.1 with
  | none =>
    have r := h.check p p below (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    exact .inl (r x hole (by intro _ k; rw [z] at k; cases k) c e)
  | some u =>
    have r := h.check p p (echo x u) (fun _ _ => .inl rfl) (fun _ _ _ _ => .inl rfl)
    have q : Echo x u x hole := by
      intro t m
      rw [z] at m; cases m
      exact .inr ⟨Nat.le_refl _,fun _ => rfl⟩
    exact (r x hole q c e).imp_right (fun g => ⟨_,rfl,g⟩)

theorem resets (h : Real (Star.U i) f) (e : (unary (f p) hole).1 = some c) (x : Cell) :
    unary (f p) hole = unary (f p) x := by
  have r := h.check p p below (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  exact r hole x (fun _ k => nomatch k) c e

end Matching.Relay
