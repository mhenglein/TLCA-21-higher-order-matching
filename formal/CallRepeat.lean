import CallSwitch

/-! Mixing a value outside Determined with even one value inside it
allows one predicate to distinguish arbitrarily many single switches. -/
namespace Matching.CallHead

open Rows CallDemand CallCode

variable {F : Frame} {K : Sig} {d : Nat} {h : 2 ≤ d} {a b : Ty}
  {k : Pick b a} {f g : F.Value a}

theorem filled_ground (f : F.Value a) (i j : Nat) :
    ground F a f (fill F i a) = ground F a f (fill F j a) := by
  induction a with
  | atom => rfl
  | arr _ _ _ ih => exact ih _

theorem plugged_ground (k : Pick b a) (x : Base F) (f : F.Value a) (i j : Nat) :
    ground F a f (plug F i x k) = ground F a f (plug F j x k) := by
  induction k with
  | first => exact filled_ground _ _ _
  | next _ ih => exact ih _

def step (F : Frame) (k : Pick b a) (f : F.Value a) (x : Base F) : Base F :=
  ground F a f (plug F 0 x k)

theorem step_read {x : Base F} (v : Inside F K h (.atom a.result) x)
    (k : Pick b a) (r : b.result = a.result) (f : F.Value a) {n : Nat} (w : n < F.limit) :
    F.read (step F k f x) n = ask F a f (plug F n x k) := by
  have z := plugged k (show Inside F K h (.atom b.result) x by rw [r]; exact v) w
  unfold step
  rw [plugged_ground k x f 0 n,← at_slot,z.2.1]

theorem whole {u : Query F a → Query F b}
    (p : Route F K h a f b k u) {x : Base F} (v : Inside F K h (.atom a.result) x) :
    step F k f x = x := by
  funext i
  have z := (step_read v k p.1 f i.isLt).trans (identity p v i.isLt)
  simp only [Frame.read,dite_eq_left i.isLt] at z
  cases e : step F k f x i <;> cases w : x i <;> rw [e,w] at z <;> simp at z ⊢
  exact Subtype.ext z

def run (F : Frame) (k : Pick b a) (x : Base F) : List (F.Value a) → Base F
  | [] => x
  | y :: ys => step F k y (run F k x ys)

theorem copies {u : Query F a → Query F b} (p : Route F K h a f b k u)
    {x : Base F} (v : Inside F K h (.atom a.result) x) (m : Nat) :
    run F k x (List.replicate m f) = x := by
  induction m with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,run,ih,whole p v]

theorem toggled {u : Query F a → Query F b} (p : Route F K h a f b k u)
    {x : Base F} (v : Inside F K h (.atom a.result) x) (w : Inside F K h a g)
    (pos : 0 < F.limit) (i j : Nat) :
    run F k x (List.replicate i f ++ g :: List.replicate j f) = step F k g x := by
  have z := plugged k (show Inside F K h (.atom b.result) x by rw [p.1]; exact v) pos
  have t : Inside F K h (.atom a.result) (step F k g x) := inside_result w _ z.1
  induction i with
  | zero => rw [List.replicate_zero,List.nil_append,run,copies p v]
  | succ n ih => rw [List.replicate_succ,List.cons_append,run,ih,whole p t]

theorem unbounded (p : Inside F K h a f) (bad : ¬ Determined F K h a f)
    (fit : (queries F a).length ≤ d) (w : Inside F K h a g) (good : Determined F K h a g) :
    ∃ b, ∃ k : Pick b a, b.result = a.result ∧
      ∃ n, n < F.limit ∧ ∃ c, ∃ x : Base F, Inside F K h (.atom a.result) x ∧
        ∀ i j : Nat, ¬ (F.read (run F k x (List.replicate (i + 1 + j) f)) n = some c ↔
          F.read (run F k x (List.replicate i f ++ g :: List.replicate j f)) n = some c) := by
  obtain ⟨b,_,k,u,r⟩ := route p bad fit
  obtain ⟨c,_,q,_,v,_,_,_,hit,_,_⟩ := outside p bad
  rw [← at_slot] at hit
  have vx := inside_result p q v
  have l : slot F a q < F.limit := by
    by_cases z : slot F a q < F.limit
    · exact z
    · simp [Frame.read,z] at hit
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) l
  obtain ⟨y,vy,e⟩ := blank F K h a.result
  refine ⟨b,k,r.1,_,l,c,?_⟩
  by_cases yes : ask F a g (plug F (slot F a q) (ground F a f q) k) = some c
  · refine ⟨y,vy,?_⟩
    intro i j
    rw [copies r vy,toggled r vy w pos,step_read vy k r.1 g l,e]
    intro eq
    exact strict_miss k r.1 vx vy hit e good ⟨yes,fun z => by cases eq.mpr z⟩
  · refine ⟨_,vx,?_⟩
    intro i j
    rw [copies r vx,toggled r vx w pos,step_read vx k r.1 g l]
    exact fun eq => yes (eq.mp hit)

end Matching.CallHead
