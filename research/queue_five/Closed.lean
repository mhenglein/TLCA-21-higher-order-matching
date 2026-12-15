import Init

/-! The observation lemma for open normal forms in the one-atom calculus.
A key is a binder site. Different copies of the same binder can obtain
different closed trees. The observer has no bound on its nesting depth. -/
namespace QueueFive

/-- A curried list of ground operations with ground result.
Arity zero means a ground argument. -/
structure Shape where
  size : Nat
  ar : Fin size → Nat

inductive Tree (s : Shape) where
  | ask (i : Fin s.size) (child : Fin (s.ar i) → Tree s)

variable {s : Shape} {X : Type}

abbrev Used (s : Shape) := (i : Fin s.size) → Option (Fin (s.ar i))
abbrev Ends (s : Shape) (X : Type) := (i : Fin s.size) → X ⊕ Fin (s.ar i)

def remember (h : Used s) (i : Fin s.size) (v : Fin (s.ar i)) : Used s :=
  fun j => if e : i = j then some (e ▸ v) else h j

def Tree.prune (h : Used s) : Tree s → Tree s
  | .ask i t =>
    match h i with
    | none => .ask i (fun a => (t a).prune (remember h i a))
    | some a => (t a).prune h

def Tree.trim (t : Tree s) := t.prune (fun _ => none)

/-- An argument either ends on an older ground variable or selects
one of its own ground arguments. -/
def Tree.last (p : Ends s X) : Tree s → X
  | .ask i t =>
    match p i with
    | .inl x => x
    | .inr a => (t a).last p

def Tree.count (p : Ends s X) (j : Fin s.size) : Tree s → Nat
  | .ask i t =>
    (if i = j then 1 else 0) +
      match p i with
      | .inl _ => 0
      | .inr a => (t a).count p j

def Agrees (h : Used s) (p : Ends s X) : Prop :=
  ∀ i a, h i = some a → p i = .inr a

theorem Agrees.more {h : Used s} {p : Ends s X} (e : Agrees h p)
    {i : Fin s.size} {a : Fin (s.ar i)} (v : p i = .inr a) :
    Agrees (remember h i a) p := by
  intro j b k
  by_cases d : i = j
  · subst j
    simp [remember] at k
    exact k ▸ v
  · simp [remember,d] at k
    exact e j b k

theorem prune_last (t : Tree s) {h : Used s} {p : Ends s X} (e : Agrees h p) :
    (t.prune h).last p = t.last p := by
  induction t generalizing h with
  | ask i t ih =>
    cases u : h i with
    | some a => simpa [Tree.prune,u,Tree.last,e i a u] using ih a e
    | none =>
      cases v : p i with
      | inl x => simp [Tree.prune,u,Tree.last,v]
      | inr a => simpa [Tree.prune,u,Tree.last,v] using ih a (e.more v)

theorem prune_count (t : Tree s) {h : Used s} {p : Ends s X} (e : Agrees h p)
    (j : Fin s.size) :
    (t.prune h).count p j = if (h j).isSome then 0 else min 1 (t.count p j) := by
  induction t generalizing h with
  | ask i t ih =>
    cases u : h i with
    | some a =>
      by_cases d : i = j
      · subst j
        simpa [Tree.prune,u] using ih a e
      · simpa [Tree.prune,u,Tree.count,e i a u,d] using ih a e
    | none =>
      cases v : p i with
      | inl x =>
        by_cases d : i = j
        · subst j
          simp [Tree.prune,u,Tree.count,v]
        · simp [Tree.prune,u,Tree.count,v,d]
      | inr a =>
        by_cases d : i = j
        · subst j
          simp [Tree.prune,u,Tree.count,v,ih a (e.more v),remember]
        · simp [Tree.prune,u,Tree.count,v,ih a (e.more v),remember,d]

theorem trim_last (t : Tree s) (p : Ends s X) : t.trim.last p = t.last p :=
  prune_last t (fun _ _ h => nomatch h)

theorem trim_count (t : Tree s) (p : Ends s X) (j : Fin s.size) :
    t.trim.count p j = min 1 (t.count p j) :=
  prune_count t (h := fun _ => none) (p := p) (fun _ _ h => nomatch h) j


/-! Arithmetic. A setting chooses the sites at which to retain all visits.
When the original value is two, one site suffices for every setting that
retains it. The site need not be unique, or even used. -/

abbrev Setting := Nat → Bool
def full : Setting := fun _ => true

structure Small (u : Setting → Nat) : Prop where
  low : u full ≤ 1 → ∀ b, u b = u full
  two : u full = 2 → ∃ k, ∀ b : Setting, b k = true → u b = 2

variable {u v : Setting → Nat}

theorem fixed (n : Nat) : Small (fun _ => n) :=
  ⟨fun _ _ => rfl,fun h => ⟨0,fun _ _ => h⟩⟩

theorem weight (k n : Nat) :
    Small (fun b => if b k then n else min 1 n) := by
  constructor
  · simp only [full,ite_true]
    intro h b
    split <;> omega
  · simp only [full,ite_true]
    exact fun h => ⟨k,fun b e => by rw [ite_eq_left e,h]⟩

theorem Small.add (a : Small u) (d : Small v) :
    Small (fun b => u b + v b) := by
  constructor
  · change u full + v full ≤ 1 → _
    intro h b
    change u b + v b = u full + v full
    rw [a.low (by omega) b,d.low (by omega) b]
  · change u full + v full = 2 → _
    intro h
    by_cases x : u full = 2
    · obtain ⟨k,r⟩ := a.two x
      exact ⟨k,fun b e => by
        change u b + v b = 2
        rw [r b e,d.low (by omega) b]; omega⟩
    by_cases y : v full = 2
    · obtain ⟨k,r⟩ := d.two y
      exact ⟨k,fun b e => by
        change u b + v b = 2
        rw [a.low (by omega) b,r b e]; omega⟩
    exact ⟨0,fun b _ => by
      change u b + v b = 2
      rw [a.low (by omega) b,d.low (by omega) b]; exact h⟩

theorem Small.mul (a : Small u) (d : Small v) :
    Small (fun b => u b * v b) := by
  by_cases x : u full = 0
  · have z : ∀ b, u b * v b = 0 := fun b => by rw [a.low (by omega) b,x,Nat.zero_mul]
    exact ⟨fun _ b => (z b).trans (z full).symm,fun h => by have := z full; omega⟩
  by_cases y : v full = 0
  · have z : ∀ b, u b * v b = 0 := fun b => by rw [d.low (by omega) b,y,Nat.mul_zero]
    exact ⟨fun _ b => (z b).trans (z full).symm,fun h => by have := z full; omega⟩
  have l : u full ≤ u full * v full := Nat.le_mul_of_pos_right _ (by omega)
  have r : v full ≤ u full * v full := Nat.le_mul_of_pos_left _ (by omega)
  constructor
  · change u full * v full ≤ 1 → _
    intro h b
    change u b * v b = u full * v full
    rw [a.low (by omega) b,d.low (by omega) b]
  · change u full * v full = 2 → _
    intro h
    by_cases e : u full = 1
    · obtain ⟨k,w⟩ := d.two (by simpa [e] using h)
      exact ⟨k,fun b j => by
        change u b * v b = 2
        rw [a.low (by omega) b,e,w b j,Nat.one_mul]⟩
    have m : u full = 2 := by omega
    rw [m,Nat.two_mul] at h
    obtain ⟨k,w⟩ := a.two m
    exact ⟨k,fun b j => by
      change u b * v b = 2
      rw [w b j,d.low (by omega) b,Nat.two_mul]; exact h⟩

theorem small_sum {I : Type} (l : List I) (f : I → Setting → Nat)
    (h : ∀ i, Small (f i)) : Small (fun b => (l.map (fun i => f i b)).sum) := by
  induction l with
  | nil => exact fixed 0
  | cons i l ih => simpa only [List.map_cons,List.sum_cons] using (h i).add ih


/-! Ground long forms over a unary letter, ground variables X and the
recorded codes. An argument at arity r extends X by r ground variables.
A zero-arity argument is included in the same rule. -/

variable {J : Type} {shape : J → Shape}

inductive Body (shape : J → Shape) : Type → Type 1 where
  | var {X : Type} (x : X) : Body shape X
  | step {X : Type} (v : Body shape X) : Body shape X
  | call {X : Type} (j : J)
      (v : (i : Fin (shape j).size) → Body shape (X ⊕ Fin ((shape j).ar i))) : Body shape X

abbrev Codes (shape : J → Shape) := (j : J) → Tree (shape j)

def Tree.apply (t : Tree s) (args : (i : Fin s.size) → (X ⊕ Fin (s.ar i)) × Nat) :
    X × Nat :=
  let p : Ends s X := fun i => (args i).1
  (t.last p, ((List.finRange s.size).map (fun i => t.count p i * (args i).2)).sum)

def Body.run (ρ : Codes shape) : {X : Type} → Body shape X → X × Nat
  | _, .var x => (x,0)
  | _, .step v => let r := v.run ρ; (r.1,r.2 + 1)
  | _, .call j v => (ρ j).apply (fun i => (v i).run ρ)

def choose (ρ : Codes shape) (key : J → Nat) (b : Setting) : Codes shape :=
  fun j => if b (key j) then ρ j else (ρ j).trim

theorem choose_full (ρ : Codes shape) (key : J → Nat) : choose ρ key full = ρ := by
  funext j
  simp [choose,full]

theorem observe (ρ : Codes shape) (key : J → Nat) (v : Body shape X) :
    (∀ b, (v.run (choose ρ key b)).1 = (v.run ρ).1) ∧
    Small (fun b => (v.run (choose ρ key b)).2) := by
  induction v with
  | var x => exact ⟨fun _ => rfl,fixed 0⟩
  | step v ih => exact ⟨ih.1,ih.2.add (fixed 1)⟩
  | @call Y j v ih =>
    let p : Ends (shape j) Y := fun i => ((v i).run ρ).1
    have ends (b : Setting) :
        (fun i => ((v i).run (choose ρ key b)).1) = p := funext fun i => (ih i).1 b
    constructor
    · intro b
      simp only [Body.run,Tree.apply,ends]
      change (choose ρ key b j).last p = (ρ j).last p
      unfold choose
      split
      · rfl
      · exact trim_last _ _
    · simp only [Body.run,Tree.apply,ends]
      apply small_sum
      intro i
      apply Small.mul _ (ih i).2
      have n := weight (key j) ((ρ j).count p i)
      simpa only [choose,apply_ite (fun t : Tree (shape j) => t.count p i),trim_count] using n

/-- Every observation of two still gives two after trimming every
recorded value except those from one original binder. -/
theorem one_site (ρ : Codes shape) (key : J → Nat) (v : Body shape X)
    (h : (v.run ρ).2 = 2) :
    ∃ k, ∀ b : Setting, b k = true → v.run (choose ρ key b) = v.run ρ := by
  obtain ⟨p,q⟩ := observe ρ key v
  obtain ⟨k,w⟩ := q.two (by rw [choose_full]; exact h)
  exact ⟨k,fun b e => Prod.ext (p b) ((w b e).trans h.symm)⟩

/-! A probe follows the projections already chosen. At all other
operations it returns a distinct ground variable. Its endpoint is the
next index. There are finitely many probes for each shape. -/

def probe (t : Tree s) (h : Used s) : Fin s.size :=
  t.last (fun i => match h i with
    | none => .inl i
    | some a => .inr a)

def rebuild (q : Used s → Fin s.size) (fallback : Tree s) :
    Nat → Used s → Tree s
  | 0, _ => fallback
  | n+1, h => .ask (q h) (fun a => rebuild q fallback n (remember h (q h) a))

def Extends (h g : Used s) := ∀ i a, h i = some a → g i = some a

theorem reconstruct (t w : Tree s) (q : Used s → Fin s.size)
    (h : Used s) (l : List (Fin s.size)) (n : Nat)
    (cover : ∀ i, h i = none → i ∈ l) (bound : l.length ≤ n)
    (seen : ∀ g, Extends h g → q g = probe t g) :
    rebuild q w n h = t.prune h := by
  induction t generalizing h l n with
  | ask i t ih =>
    cases v : h i with
    | some a =>
      simp only [Tree.prune,v]
      apply ih a h l n cover bound
      intro g gh
      simpa [probe,Tree.last,gh i a v] using seen g gh
    | none =>
      have root : q h = i := by
        simpa [probe,Tree.last,v] using seen h (fun _ _ e => e)
      have less : (l.filter (fun j => decide (i ≠ j))).length < l.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨i,cover i v,by simp⟩
      cases n with
      | zero => omega
      | succ n =>
        simp only [rebuild,Tree.prune,v]
        rw [root]
        apply congrArg (Tree.ask i)
        funext a
        apply ih a (remember h i a) (l.filter (fun j => decide (i ≠ j))) n _ (by omega)
        · intro g gh
          have old : Extends h g := by
            intro j b e
            apply gh
            by_cases d : i = j
            · subst j; simp [v] at e
            · simp [remember,d,e]
          have new : g i = some a := gh i a (by simp [remember])
          simpa [probe,Tree.last,new] using seen g old
        · intro j e
          by_cases d : i = j
          · subst j; simp [remember] at e
          · exact List.mem_filter.mpr ⟨cover j (by simpa [remember,d] using e),decide_eq_true d⟩

theorem probe_recovers (t w : Tree s) :
    rebuild (probe t) w s.size (fun _ => none) = t.trim :=
  reconstruct t w (probe t) _ (List.finRange s.size) s.size
    (fun i _ => List.mem_finRange i) (by simp) (fun _ _ => rfl)

end QueueFive
