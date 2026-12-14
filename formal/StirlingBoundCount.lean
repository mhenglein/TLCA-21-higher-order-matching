import StirlingBoundCalls

/-!
Count closed descriptions of calls rather than expanding substituted terms.
A free occurrence stores its supplied value. A local occurrence stores its
index before the supplied environment. Seven slots per new block suffice.
-/
namespace Matching.StirlingBound
noncomputable section
variable {I : Type}

def labels (p : Tests I) (D : Nat) : List (Label I) :=
  (List.range (7*(D+1))).map Label.bound ++
    (sRows.rows.map fun s => Label.given (.low s)) ++
    (p.dom.rows.map fun i => Label.given (.high i)) ++
    [.given .ask,.given (.val false),.given (.val true),.given (.bit false),.given (.bit true)]

theorem labels_length (p : Tests I) (D : Nat) :
    (labels p D).length = 7*(D+1) + sRows.rows.length + p.dom.rows.length + 5 := by
  simp [labels,Nat.add_assoc]

theorem supplied (p : Tests I) (D : Nat) (t : Token I) : .given t ∈ labels p D := by
  cases t with
  | val b | bit b => cases b <;> simp [labels]
  | ask => simp [labels]
  | low s => simp [labels,sRows.all s]
  | high i => simp [labels,p.dom.all i]

def fixLabel (k : Nat) (e : Env I) : Label I → Label I
  | .given t => .given t
  | .bound n => if n < k then .bound n else .given (e.getD (n-k) (.val false))

theorem fix_mem (p : Tests I) (D k : Nat) (b : k ≤ 7*(D+1)) (e : Env I) (l : Label I) :
    fixLabel k e l ∈ labels p D := by
  cases l with
  | given => exact supplied _ _ _
  | bound n =>
    rw [fixLabel]
    split
    · next h => simp [labels,Nat.lt_of_lt_of_le h b]
    · exact supplied _ _ _

theorem fix_fetch (e u : Env I) (l : Label I) :
    fetch (u ++ e) l = fetch u (fixLabel u.length e l) := by
  cases l with
  | given => rfl
  | bound n =>
    by_cases b : n < u.length <;>
      simp [fetch,fixLabel,List.getD_eq_getElem?_getD,List.getElem?_append,b]

def capture (k : Nat) (e : Env I) : Body I → Body I
  | .tip l => .tip (fixLabel k e l)
  | .call l a b c => .call (fixLabel k e l) (capture (k+7) e a) (capture k e b) (capture k e c)

theorem capture_correct (p : Tests I) (leaf : (I → Bool) → Bool) (e : Env I) (a : Body I)
    (u : Env I) :
    interpret p leaf a (u ++ e) = interpret p leaf (capture u.length e a) u := by
  induction a generalizing u with
  | tip => rw [capture,interpret,interpret,fix_fetch]
  | call l a b c ha hb hc =>
    rw [capture,interpret,interpret,fix_fetch,hb,hc]
    congr 1
    funext s x y
    simpa only [List.append_assoc,List.length_append,frame_length,Nat.add_comm 7]
      using ha (frame s x y ++ u)

theorem capture_record (p : Tests I) (e : Env I) (a : Body I) :
    record p a e = record p (capture 7 e a) [] := by
  funext i
  simpa only [frame_length,List.append_nil,record,answer]
    using capture_correct p star e a (frame (.one (p.top i)) false true)

def pairs {A B C : Type} (f : A → B → C) (l : List A) (r : List B) : List C :=
  l.flatMap fun x => r.map (f x)

theorem pair_length {A B C : Type} (f : A → B → C) (l : List A) (r : List B) :
    (pairs f l r).length = l.length * r.length := by
  simp only [pairs,List.length_flatMap,List.length_map,
    List.map_const',List.sum_replicate_nat]

theorem pair_mem {A B C : Type} (f : A → B → C) {l : List A} {r : List B} {x : A} {y : B}
    (a : x ∈ l) (b : y ∈ r) : f x y ∈ pairs f l r :=
  List.mem_flatMap.mpr ⟨_,a,List.mem_map.mpr ⟨_,b,rfl⟩⟩

def codes (ls : List (Label I)) : Nat → List (Body I)
  | 0 => ls.map Body.tip
  | d+1 =>
    let s := codes ls d
    ls.map Body.tip ++ pairs (fun l t => Body.call l t.1 t.2.1 t.2.2)
      ls (pairs Prod.mk s (pairs Prod.mk s s))

theorem capture_mem (p : Tests I) (D d k : Nat) (e : Env I) (a : Body I)
    (h : a.cost ≤ d) (b : k + 7*d ≤ 7*(D+1)) : capture k e a ∈ codes (labels p D) d := by
  induction d generalizing k a with
  | zero =>
    cases a with
    | tip l => exact List.mem_map.mpr ⟨_,fix_mem p D k (by omega) e l,rfl⟩
    | call => simp [Body.cost] at h
  | succ d ih =>
    rw [codes, List.mem_append]
    cases a with
    | tip l => exact .inl (List.mem_map.mpr ⟨_,fix_mem p D k (by omega) e l,rfl⟩)
    | call l a c f =>
      rw [Body.cost] at h
      exact .inr (pair_mem _ (fix_mem p D k (by omega) e l)
        (pair_mem Prod.mk (ih (k+7) a (by omega) (by omega))
          (pair_mem Prod.mk (ih k c (by omega) (by omega)) (ih k f (by omega) (by omega)))))

def slots : Nat → Nat
  | 0 => 1
  | d+1 => 1 + 3 * slots d

theorem slots_lt (d : Nat) : slots d < 3 ^ (d+1) := by
  induction d with
  | zero => decide
  | succ d ih => rw [slots,Nat.pow_succ 3 (d+1)]; omega

theorem code_count (ls : List (Label I)) (d M : Nat)
    (h : 2 * ls.length ≤ M) (pos : 0 < M) : (codes ls d).length ≤ M ^ slots d := by
  induction d with
  | zero => rw [codes,List.length_map,slots,Nat.pow_one]; omega
  | succ d ih =>
    let n := (codes ls d).length
    let m := M ^ slots d
    have p : 1 ≤ m * (m * m) := by
      have hm : 0 < m := Nat.pow_pos pos
      exact Nat.mul_pos hm (Nat.mul_pos hm hm)
    have t : n * (n * n) ≤ m * (m * m) := Nat.mul_le_mul ih (Nat.mul_le_mul ih ih)
    simp only [codes,List.length_append,List.length_map,pair_length]
    rw [slots,Nat.pow_add,Nat.pow_one,Nat.mul_comm 3,Nat.pow_mul]
    change ls.length + ls.length * (n * (n * n)) ≤ M * m ^ 3
    have r : m ^ 3 = m * (m * m) := by
      rw [Nat.pow_succ, Nat.pow_two,Nat.mul_assoc]
    rw [r]
    have w := Nat.mul_le_mul_left ls.length p
    have z := Nat.mul_le_mul_left ls.length t
    have big := Nat.mul_le_mul_right (m * (m * m)) h
    rw [Nat.mul_assoc] at big
    simp only [Nat.mul_one] at w
    omega

/-- The inequality counts all recorded strings, even those arising from
    non-projections. It is independent of the size of supplied tables. -/
theorem missing_call (p : Tests I) (D b : Nat) (labels_fit : 2*(labels p D).length ≤ 2^b)
    (few : 3^(D+1) * b < p.dom.rows.length) : ∃ H, Avoids p D H := by
  have small : (codes (labels p D) D).length < 2 ^ p.dom.rows.length := by
    apply Nat.lt_of_le_of_lt (code_count _ _ _ labels_fit (Nat.pow_pos (by decide)))
    rw [← Nat.pow_mul, Nat.mul_comm b]
    exact Nat.pow_lt_pow_right (by decide)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt (slots_lt D))) few)
  obtain ⟨H,h⟩ := missing p.dom _ (fun a => record p a []) small
  refine ⟨H,fun a ha e => ?_⟩
  rw [capture_record]
  exact h _ (capture_mem p D D 7 e a ha (by omega))

end
end Matching.StirlingBound
