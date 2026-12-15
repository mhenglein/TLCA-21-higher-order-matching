import RouteSpine

/-! Number the direct argument positions from zero. Switch the first
m positions of matching result atom to a fixed ground response. -/
namespace Matching.Routes

open Rows CallDemand CallCode CallHead

variable {F : Frame} {K : Sig} {d n i m : Nat} {h : 2 ≤ d}
  {a b t : Ty} {q r : Query F a} {c : Code} {f g : F.Value a}
  {x y : Base F}

def number : {b a : Ty} → Pick b a → Nat
  | _, _, .first => 0
  | _, _, .next k => number k + 1

theorem small (k : Pick b a) : number k < a.arity := by
  induction k with
  | first => exact Nat.succ_pos _
  | next _ ih => exact Nat.succ_lt_succ ih

theorem unique (k : Pick b a) (z : Pick t a) (e : number k = number z) :
    (⟨b,k⟩ : Σ b, Pick b a) = ⟨t,z⟩ := by
  induction k generalizing t with
  | first => cases z <;> simp [number] at e ⊢
  | @next a s k ih =>
    cases z with
    | first => simp [number] at e
    | next z =>
      have p := ih z (Nat.succ.inj e)
      exact congrArg (fun l : Σ b, Pick b a =>
        (⟨l.1,.next l.2⟩ : Σ b, Pick b (s ⇒ a))) p

theorem chosen {v w : F.Value b} (z : Pair F a q r b v w) :
    ∃ k : Pick b a, v = get F k q ∧ w = get F k r := by
  induction z with
  | first => exact ⟨.first,rfl,rfl⟩
  | next _ ih =>
    obtain ⟨k,f,g⟩ := ih
    exact ⟨.next k,f,g⟩

def board (F : Frame) (i n : Nat) (x y : Base F) : (a : Ty) → Nat → Query F a
  | .atom _, _ => n
  | .arr b a, m =>
    (if b.result = i then constant F (if 0 < m then x else y) b
      else (F.view b).up (fun _ => some (.var 0)), board F i n x y a (m-1))

theorem entry (k : Pick b a) (m : Nat) :
    get F k (board F i n x y a m) =
      if b.result = i then constant F (if number k < m then x else y) b
      else (F.view b).up (fun _ => some (.var 0)) := by
  induction k generalizing m with
  | first => rfl
  | next k ih =>
    simp only [CallHead.get,board,number,ih]
    simp only [show number k < m-1 ↔ number k+1 < m by omega]
    rfl

theorem ready (vx : Inside F K h (.atom i) x) (vy : Inside F K h (.atom i) y)
    (s : n < F.limit) (a : Ty) (m : Nat) :
    Valid F K h a (board F i n x y a m) ∧ slot F a (board F i n x y a m) = n := by
  induction a generalizing m with
  | atom => exact ⟨s,rfl⟩
  | arr b a _ ih =>
    obtain ⟨v,e⟩ := ih (m-1)
    refine ⟨⟨?_,v⟩,e⟩
    change Inside F K h b (if b.result = i then _ else _)
    split
    · next eq =>
      apply constant_inside
      rw [eq]
      split <;> assumption
    · exact probe _ _ _ _ _

theorem linked (vx : Inside F K h (.atom i) x) (s : F.read x n = some c)
    (z : ∀ p, F.read y p = none) (a : Ty) (j m : Nat) :
    SameParts F K h c a (board F i n x y a j) (board F i n x y a m) := by
  intro b v w t u _ r g ne
  obtain ⟨k,rfl,rfl⟩ := chosen t
  rw [entry,entry]
  by_cases e : b.result = i
  · have neg (l : Nat) : F.read (if number k < l then x else y) (slot F b u) ≠ some r := by
      split
      · exact fun ok => Nat.ne_of_lt (short g ne) (uniform vx _ n r c ok s)
      · rw [z]; simp
    rw [ite_eq_left e,ite_eq_left e,constant_ask,constant_ask]
    exact iff_of_false (neg _) (neg _)
  · rw [ite_eq_right e,ite_eq_right e]

end Matching.Routes
