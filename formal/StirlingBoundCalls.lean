import StirlingBoundTables

/-!
Saturated heads, after interpreting the rigids. A first child is an
argument body under at most seven binders. Ground children add no binders.
The later translation works on all closed long answers in Matching.Tm.
-/
namespace Matching.StirlingBound
noncomputable section
open Classical

abbrev Tuple := Fin 5 → Bool
abbrev QRow := Tuple → Bool
abbrev SRow := QRow → Bool
abbrev HRow := SRow → Bool
abbrev URow := HRow → Bool

def five : Domain (Fin 5) := ⟨List.finRange 5, List.mem_finRange, List.nodup_finRange _⟩
def tuples := five.bits
def qRows := tuples.bits
def sRows := qRows.bits
def hRows := sRows.bits
def uRows := hRows.bits

inductive Token (I : Type) where
  | val (b : Bool)
  | bit (b : Bool)
  | low (s : SRow)
  | high (i : I)
  | ask

/-- At order seven the extra high labels are harmless overcounting.
At order nine they name the extra tables called Z' in the paper. -/
structure Tests (I : Type) where
  dom : Domain I
  top : I → Token I
  high : I → URow

def seven : Tests SRow := ⟨sRows, .low, fun _ _ => false⟩
def nine : Tests URow := ⟨uRows, .high, id⟩

variable {I : Type}
abbrev Env (I : Type) := List (Token I)

inductive Inputs (I : Type) where
  | one (a : Token I)
  | bits (a : Tuple)

/-- de Bruijn index zero is the second continuation. Padding is inaccessible. -/
def frame (a : Inputs I) (x y : Bool) : Env I :=
  match a with
  | .one t => [.val y,.val x,t,.val false,.val false,.val false,.val false]
  | .bits f => [.val y,.val x,.bit (f 4),.bit (f 3),.bit (f 2),.bit (f 1),.bit (f 0)]

theorem frame_length (a : Inputs I) (x y : Bool) : (frame a x y).length = 7 := by
  cases a <;> rfl

inductive Label (I : Type) where
  | given (v : Token I)
  | bound (j : Nat)

def fetch (e : Env I) : Label I → Token I
  | .given t => t
  | .bound n => e.getD n (.val false)

inductive Body (I : Type) where
  | tip (l : Label I)
  | call (l : Label I) (arg left right : Body I)

def Body.cost : Body I → Nat
  | .tip _ => 0
  | .call _ a b c => max a.cost (max b.cost c.cost) + 1

def ground : Token I → Bool
  | .val b => b
  | _ => false

abbrev Bin := Bool → Bool → Bool

def node (p : Tests I) (leaf : (I → Bool) → Bool) (a : Inputs I → Bin)
    (x y : Bool) : Token I → Bool
  | .val b => b
  | .bit b => chooseBit b x y
  | .low s => run tuples (fun t => a (.bits t)) (fun f => chooseBit (s f) x y)
  | .high i => run sRows (fun s => a (.one (.low s))) (fun f => chooseBit (p.high i f) x y)
  | .ask => run p.dom (fun i => a (.one (p.top i))) leaf

def interpret (p : Tests I) (leaf : (I → Bool) → Bool) : Body I → Env I → Bool
  | .tip l, e => ground (fetch e l)
  | .call l a b c, e => node p leaf
      (fun s x y => interpret p leaf a (frame s x y ++ e))
      (interpret p leaf b e) (interpret p leaf c e) (fetch e l)

def star {I : Type} (_ : I → Bool) := false
def changed (H : I → Bool) (h : I → Bool) : Bool := decide (h = H)

/-- The four possible operations on two fresh ground variables. -/
def Simple (f : Bin) : Prop :=
  (∃ c, ∀ x y, f x y = c) ∨ (∃ b, f = chooseBit b)

theorem simple_const (b : Bool) : Simple (fun _ _ => b) := .inl ⟨b,fun _ _ => rfl⟩

theorem simple_apply {q x y : Bin} (a : Simple q) (b : Simple x) (c : Simple y) :
    Simple (fun i j => q (x i j) (y i j)) := by
  rcases a with ⟨v,h⟩ | ⟨k,rfl⟩
  · exact .inl ⟨v,fun _ _ => h _ _⟩
  · cases k
    · exact b
    · exact c

/-- Operations may depend on both fresh variables. They preserve the
    four possibilities whenever their continuation arguments do. -/
theorem simple_run {J : Type} (d : Domain J) (op : Bool → Bool → J → Bin)
    (leaf : Bool → Bool → (J → Bool) → Bool)
    (ho : ∀ k x y, Simple x → Simple y → Simple (fun i j => op i j k (x i j) (y i j)))
    (hl : ∀ f, Simple (fun i j => leaf i j f)) :
    Simple (fun i j => run d (op i j) (leaf i j)) := by
  let lifted (k : J) (x y : Bin) : Bin := fun i j => op i j k (x i j) (y i j)
  let ls (f : J → Bool) : Bin := fun i j => leaf i j f
  have eq : (fun i j => run d (op i j) (leaf i j)) = run d lifted ls := by
    funext i j
    exact (run_map d lifted ls (fun f => f i j) (op i j) (fun _ _ _ => rfl)).symm
  rw [eq]
  exact run_closed d lifted ls Simple ho hl

def SimpleToken (f : Bool → Bool → Token I) :=
  (∃ t, ∀ i j, f i j = t) ∨ ∃ v : Bin, Simple v ∧ ∀ i j, f i j = .val (v i j)

def SimpleEnv (e : Bool → Bool → Env I) :=
  ∀ n, SimpleToken (fun i j => (e i j).getD n (.val false))

theorem fixed_env (e : Env I) : SimpleEnv (fun _ _ => e) :=
  fun _ => .inl ⟨_,fun _ _ => rfl⟩

theorem simple_frame {e : Bool → Bool → Env I} (h : SimpleEnv e)
    (s : Inputs I) {x y : Bin} (hx : Simple x) (hy : Simple y) :
    SimpleEnv (fun i j => frame s (x i j) (y i j) ++ e i j) := by
  intro n
  by_cases q : n < 7
  · match n with
    | 0 => exact .inr ⟨y,hy,fun _ _ => by cases s <;> rfl⟩
    | 1 => exact .inr ⟨x,hx,fun _ _ => by cases s <;> rfl⟩
    | n+2 =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append, frame_length, ite_eq_left q]
      cases s <;> simp only [frame, List.getElem?_cons_succ] <;>
        exact .inl ⟨_,fun _ _ => rfl⟩
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_append, frame_length, ite_eq_right q]
    exact h (n-7)

theorem simple_body (p : Tests I) (leaf : (I → Bool) → Bool) (a : Body I)
    (e : Bool → Bool → Env I) (he : SimpleEnv e) :
    Simple (fun i j => interpret p leaf a (e i j)) := by
  have ref {r : Bool → Bool → Env I} (hr : SimpleEnv r) (l : Label I) :
      SimpleToken (fun i j => fetch (r i j) l) := by
    cases l with
    | given t => exact .inl ⟨_,fun _ _ => rfl⟩
    | bound n => exact hr n
  induction a generalizing e with
  | tip l =>
    rcases ref he l with ⟨t,h⟩ | ⟨v,hv,h⟩
    · exact .inl ⟨ground t,fun i j => congrArg ground (h i j)⟩
    · simp only [interpret,h,ground]; exact hv
  | call l a b c ha hb hc =>
    rcases ref he l with ⟨t,h⟩ | ⟨v,hv,h⟩
    · simp only [interpret,h]
      cases t with
      | val k => exact simple_const k
      | bit k => exact simple_apply (.inr ⟨k,rfl⟩) (hb e he) (hc e he)
      | low s =>
        unfold node
        apply simple_run
        · exact fun t _ _ hx hy => ha _ (simple_frame he (.bits t) hx hy)
        · exact fun f => simple_apply (.inr ⟨s f,rfl⟩) (hb e he) (hc e he)
      | high u =>
        unfold node
        apply simple_run
        · exact fun s _ _ hx hy => ha _ (simple_frame he (.one (.low s)) hx hy)
        · exact fun f => simple_apply (.inr ⟨p.high u f,rfl⟩) (hb e he) (hc e he)
      | ask =>
        unfold node
        apply simple_run
        · exact fun k _ _ hx hy => ha _ (simple_frame he (.one (p.top k)) hx hy)
        · exact fun _ => simple_const _
    · simp only [interpret,h,node]; exact hv

def answer (p : Tests I) (a : Body I) (e : Env I) (i : I) : Bin :=
  fun x y => interpret p star a (frame (.one (p.top i)) x y ++ e)

def record (p : Tests I) (a : Body I) (e : Env I) : I → Bool :=
  fun i => answer p a e i false true

theorem simple_answer (p : Tests I) (a : Body I) (e : Env I) (i : I) :
    Simple (answer p a e i) :=
  simple_body _ _ _ _
    (simple_frame (fixed_env e) (.one (p.top i)) (.inr ⟨false,rfl⟩) (.inr ⟨true,rfl⟩))

theorem invisible (p : Tests I) (a : Body I) (e : Env I) (H : I → Bool)
    (miss : record p a e ≠ H) :
    run p.dom (answer p a e) star = run p.dom (answer p a e) (changed H) := by
  by_cases c : ∃ i v, ∀ x y, answer p a e i x y = v
  · obtain ⟨i,h⟩ := c
    exact constant_level _ _ i h _ _
  have op : answer p a e = fun i => chooseBit (record p a e i) := by
    funext i
    obtain ⟨b,h⟩ := (simple_answer p a e i).resolve_left (fun k => c ⟨i,k⟩)
    unfold record
    rw [h]
    cases b <;> rfl
  rw [op,lookup,lookup]
  simp [star,changed,miss]

def Avoids (p : Tests I) (D : Nat) (H : I → Bool) :=
  ∀ a : Body I, a.cost ≤ D → ∀ e, record p a e ≠ H

/-- Induction uses the entire first child on *every* fresh pair x,y.
    In particular the continuation values in a table may themselves depend on y. -/
theorem nested (p : Tests I) (D : Nat) (H : I → Bool) (miss : Avoids p D H)
    (a : Body I) (h : a.cost ≤ D) (e : Env I) :
    interpret p star a e = interpret p (changed H) a e := by
  induction a generalizing e with
  | tip => rfl
  | call l a b c ha hb hc =>
    rw [Body.cost] at h
    have small : a.cost ≤ D := by omega
    have eq : (fun s x y => interpret p (changed H) a (frame s x y ++ e)) =
        (fun s x y => interpret p star a (frame s x y ++ e)) := by
      funext s x y; exact (ha small _).symm
    rw [interpret,interpret,eq,hb (by omega),hc (by omega)]
    cases fetch e l with
    | ask => exact invisible p a e H (miss a small e)
    | _ => rfl

end
end Matching.StirlingBound
