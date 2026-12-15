import RouteGap

/-! Any single fixed input position found at three rows continues
to work on larger tables if the head and one successful code persist. -/
namespace Matching.Routes

open Rows CallDemand CallCode CallHead

variable {F : Frame} {K : Sig} {d n i m : Nat} {h : 2 ≤ d}
  {a b t : Ty} {q r : Query F a} {c : Code} {f g : F.Value a}
  {x y : Base F}

variable {k : Pick b a}

theorem Focus.changeBudget {d' : Nat} {h' : 2 ≤ d'}
    (p : Focus F K d a f k) (fit : 3 ≤ d) (fit' : 3 ≤ d')
    (v : Light F K h' a.result n x y c) (u : Inside F K h' a f) :
    Focus F K d' a f k := by
  let Q := board F a.result n x y a
  have eq (m) : ask F a f (Q m) = F.read (if number k < m then x else y) n := by
    have t : get F k (Q m) = constant F (if number k < m then x else y) b := by
      unfold Q
      rw [entry,ite_eq_left p.1]
    rw [← at_slot,p.fixed fit t]
    exact congrArg (F.read _) (v.ok a m).2
  have j : Jump F a n x y c f (number k) := by
    change ask F a f (Q _) = some c ∧ ask F a f (Q _) ≠ some c
    rw [eq,eq,ite_eq_left (Nat.lt_succ_self _),ite_eq_right (Nat.lt_irrefl _),v.miss]
    exact ⟨v.hit,by simp⟩
  obtain ⟨t,l,r,z⟩ := focus_jump fit' u v j
  cases Routes.unique l k r
  exact z

def All (F : Frame) (K : Sig) (a : Ty) (f : F.Value a) :=
  ∀ d, ∀ h : 2 ≤ d, Inside F K h a f

def Every (F : Frame) (K : Sig) (a : Ty) (f : F.Value a) (k : Pick b a) :=
  ∀ d, 3 ≤ d → Focus F K d a f k

def Admissible (F : Frame) (K : Sig) (a : Ty) (q : Query F a) :=
  ∀ d, ∀ h : 2 ≤ d, Valid F K h a q

theorem rises (u : All F K a f) (w : All F K a g)
    (p : Admissible F K a q) (t : ask F a f q = some c)
    (s : Focus F K 3 a g k) : Every F K a g k := by
  intro d l
  have h : 2 ≤ d := by omega
  obtain ⟨_,v⟩ := show_light (u d h) (p d h) t
  exact s.changeBudget (Nat.le_refl _) l v (w d h)

theorem slot_bound (v : Valid F K h a q) : slot F a q < F.limit := by
  induction a with
  | atom => exact v
  | arr _ _ _ ih => exact ih v.2

theorem Every.real (p : Every F K a f k) (v : Admissible F K a q) :
    ∃ r : Query F b, Admissible F K b r ∧ slot F b r = slot F a q ∧
      ground F b (get F k q) r = ground F a f q := by
  let S (d : Nat) (r : Query F b) :=
    (∀ h : 2 ≤ d, Valid F K h b r) ∧ slot F b r = slot F a q ∧
      ground F b (get F k q) r = ground F a f q
  have mono (d l) (le : d ≤ l) (r) (e : S l r) : S d r :=
    ⟨fun h => RootBit.valid_down le (e.1 (Nat.le_trans h le)),e.2⟩
  have each (d) : ∃ r ∈ queries F b, S d r := by
    let m := d+3
    have l : 3 ≤ m := by unfold m; omega
    have h : 2 ≤ m := by omega
    have t := (p m l).one l q
    have o : 1 ≤ m := by omega
    have clean : ∀ {s : Ty} {x : Fin 1 → F.Value s}, (opened F o a (fun _ => q)).given s x →
        Inside F K h s (x (0 : Fin 1)) := by
      rintro s x (⟨j,rfl⟩|⟨n,rfl⟩)
      · exact (valid_inputs (v m h) (v m h) (pair j _ _)).1
      · exact probe _ _ _ _ _
    obtain ⟨r,e,z,w⟩ := Path.tail t (0 : Fin 1) (slot F a q) clean (slot_bound (v m h))
    exact ⟨r,listed w,mono d m (Nat.le_add_right _ _) r ⟨fun _ => w,e,z⟩⟩
  obtain ⟨r,_,m⟩ := LimitTest.fixed (queries F b) S mono each
  exact ⟨r,fun d => (m d).1,(m 2).2⟩

end Matching.Routes
