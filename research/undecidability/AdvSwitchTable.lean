import AdvBranchPort

/-! # Controlled choices and their limits -/

/-! The extra run doubles the selected action at all positions.
A change from one to two must cost at least four on that run. -/
namespace Matching.Adversary.Switch

abbrev Run (J : Type) := Option (J → Bool)

variable {J : Type}

def lo : Run J := some (fun _ => false)
def hi : Run J := some (fun _ => true)
def boost : Run J := none

def level (s : Bool) : Nat := if s then 2 else 1

structure Cost (w : Run J → Nat) : Prop where
  lower : ∀ s, w lo ≤ w (some s)
  upper : ∀ s, w (some s) ≤ w hi
  grows : w hi ≤ w boost
  zero : w lo = 0 → ∀ s, w s = 0
  small : w lo = 1 → 2 ≤ w hi → w boost ≤ 4 →
    w boost = 4 ∧ ∃ j, ∀ s, w (some s) = level (s j)

variable {v w : Run J → Nat}

theorem fixed (m : Nat) : Cost (J := J) (fun _ => m) :=
  ⟨fun _ => Nat.le_refl _,fun _ => Nat.le_refl _,Nat.le_refl _,fun e _ => e,
    fun h k => by omega⟩

theorem Cost.between (c : Cost v) (s : Run J) : v lo ≤ v s ∧ v s ≤ v boost := by
  cases s with
  | none => exact ⟨Nat.le_trans (c.lower _) c.grows,Nat.le_refl _⟩
  | some a => exact ⟨c.lower a,Nat.le_trans (c.upper a) c.grows⟩

theorem Cost.add (c : Cost v) (d : Cost w) : Cost (fun s => v s + w s) := by
  refine ⟨fun s => Nat.add_le_add (c.lower s) (d.lower s),
    fun s => Nat.add_le_add (c.upper s) (d.upper s),Nat.add_le_add c.grows d.grows,?_,?_⟩
  · intro h s
    rw [c.zero (by omega),d.zero (by omega)]
  · intro a b e
    by_cases k : v lo = 0
    · have q : v = (fun _ => 0) := funext (c.zero k)
      subst v
      simp only [Nat.zero_add] at a b e ⊢
      exact d.small a b e
    · have q : w = (fun _ => 0) := funext (d.zero (by omega))
      subst w
      simp only [Nat.add_zero] at a b e ⊢
      exact c.small a b e

def choose (j : J) (l h : Run J → Nat) : Run J → Nat
  | none => h boost + h boost
  | some s => if s j then h (some s) else l (some s)

theorem Cost.toggle (j : J) (c : Cost v) (d : Cost w) (m : ∀ s, v s ≤ w s)
    (z : ∀ s, v s = 0 → w s = 0) : Cost (choose j v w) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro s
    change v lo ≤ (if s j then w (some s) else v (some s))
    split
    · exact Nat.le_trans (c.lower s) (m _)
    · exact c.lower s
  · intro s
    change (if s j then w (some s) else v (some s)) ≤ w hi
    split
    · exact d.upper s
    · exact Nat.le_trans (m _) (d.upper s)
  · change w hi ≤ w boost + w boost
    exact Nat.le_trans d.grows (Nat.le_add_right _ _)
  · intro h s
    have a := c.zero h
    have b := d.zero (z _ h)
    cases s <;> simp [choose,a,b]
  · intro p q k
    change v lo = 1 at p
    change 2 ≤ w hi at q
    change w boost + w boost ≤ 4 at k
    have g := d.grows
    have b : w boost = 2 := by omega
    have e := m boost
    have a : v hi = 1 := by
      have x : v lo ≤ v hi := c.lower _
      have y := c.grows
      by_cases r : v hi = 2
      · have := (c.small p (by omega) (by omega)).1
        omega
      · omega
    have r : w lo = 2 := by
      have x := m lo
      have y := (d.between lo).2
      by_cases r : w lo = 1
      · have := (d.small r q (by omega)).1
        omega
      · omega
    refine ⟨show w boost + w boost = 4 by omega,j,fun s => ?_⟩
    have x := c.lower s
    have y := c.upper s
    have u := d.lower s
    have t := d.upper s
    simp only [choose,level]
    split <;> omega

end Matching.Adversary.Switch

/-! In addition to the costs, keep the ordinary logical relations
at each individual environment. This allows comparison of two methods
of passing a unary argument to an arbitrary higher-order term. -/
namespace Matching.Adversary.Switch

open Trim
open Powers (Counts Model Tape offset offset_zero offset_add black dark up nil)

variable {J : Type} {a b : Ty} {Γ : Ctx}

structure Order where
  R : Option Nat → Option Nat → Prop
  refl : ∀ x, R x x
  move : ∀ n x y, R x y → R (offset n x) (offset n y)

def related (r : Order) : (a : Ty) → Model a → Model a → Prop
  | .atom _, x, y => r.R x y
  | .arr a b, f, g => ∀ x y, related r a x y → related r b (f x) (g y)

theorem black_rel (r : Order) (a : Ty) : related r a (black a) (black a) := by
  induction a with
  | atom => exact r.refl none
  | arr _ _ _ ih => exact fun _ _ _ => ih

theorem related_term (r : Order) (t : Tm Γ a) (e f : Assignment Counts Γ)
    (p : ∀ {c} (j : Var Γ c), related r c (e j) (f j)) :
    related r a (eval dark e t) (eval dark f t) := by
  induction t with
  | var i => exact p i
  | con => exact black_rel _ _
  | app _ _ ih k => exact ih e f p _ _ (k e f p)
  | lam _ ih =>
    intro u v h
    apply ih (extend u e) (extend v f)
    intro _ x
    cases x with
    | vz => exact h
    | vs i => exact p i

abbrev Col (J : Type) (a : Ty) := Run J → Tape → Model a

def Local (v : Col J a) :=
  ∀ s e r, related r a (v s e) (v s e)

def Ground (v : Run J → Tape → Option Nat) :=
  (∀ s e, v s e = none) ∨
    ∃ j w, Cost w ∧ ∀ s e, v s e = offset (w s) (e j)

def Good : (a : Ty) → Col J a → Prop
  | .atom _, v => Ground v
  | .arr a b, f => ∀ (ρ : Nat → Nat) (u : Col J a), Local u → Good a u →
      Good b (fun s e => f s (e ∘ ρ) (u s e))

structure Safe (v : Col J a) : Prop where
  localRel : Local v
  good : Good a v

theorem Safe.rename {v : Col J a} (h : Safe v) (ρ : Nat → Nat) :
    Safe (fun s e => v s (e ∘ ρ)) := by
  refine ⟨fun s _ => h.localRel s _,?_⟩
  cases a with
  | atom =>
    rcases h.good with k | ⟨j,w,c,k⟩
    · exact Or.inl (fun s e => k s _)
    · exact Or.inr ⟨ρ j,w,c,fun s e => k s _⟩
  | arr => exact fun τ => h.good (τ ∘ ρ)

theorem Safe.ap {f : Col J (a ⇒ b)} {x : Col J a} (p : Safe f) (q : Safe x) :
    Safe (a := b) (fun s e => f s e (x s e)) :=
  ⟨fun s e r => p.localRel s e r _ _ (q.localRel s e r),p.good id x q.localRel q.good⟩

theorem bottom (a : Ty) : Good (J := J) a (fun _ _ => black a) := by
  induction a with
  | atom => exact Or.inl fun _ _ => rfl
  | arr _ _ _ ih => exact fun _ _ _ _ => ih

theorem safe_term (t : Tm Γ a) (v : Run J → Tape → Assignment Counts Γ)
    (p : ∀ {b} (j : Var Γ b), Safe (fun s e => v s e j)) :
    Safe (fun s e => eval dark (v s e) t) := by
  induction t with
  | var j => exact p j
  | con => exact ⟨fun _ _ _ => black_rel _ _,bottom _⟩
  | app _ _ ih k => exact (ih v p).ap (k v p)
  | lam t ih =>
    refine ⟨fun s e r => related_term r (.lam t) _ _ (fun j => (p j).localRel s e r),?_⟩
    intro ρ u a b
    apply Safe.good
    apply ih (fun s e => extend (u s e) (v s (e ∘ ρ)))
    intro _ i
    cases i with
    | vz => exact ⟨a,b⟩
    | vs j => exact (p j).rename ρ

theorem coordinate (j : Nat) : Safe (J := J) (a := o) (fun _ e => e j) :=
  ⟨fun _ _ r => r.refl _,Or.inr ⟨j,fun _ => 0,fixed _,fun _ _ => (offset_zero _).symm⟩⟩

theorem Ground.move {v : Run J → Tape → Option Nat} (h : Ground v)
    {w : Run J → Nat} (c : Cost w) : Ground (fun s e => offset (w s) (v s e)) := by
  rcases h with k | ⟨j,p,d,k⟩
  · exact Or.inl (fun s e => by dsimp only; rw [k]; rfl)
  · exact Or.inr ⟨j,_,c.add d,fun s e => by dsimp only; rw [k,offset_add]⟩

theorem shifts {w : Run J → Nat} (c : Cost w) :
    Safe (a := U) (fun s _ => offset (w s)) :=
  ⟨fun _ _ r => r.move _,fun _ _ _ h => Ground.move h c⟩

theorem next_safe : Safe (J := J) (a := U) (fun _ _ => up) := by
  have h : up = offset 1 := by
    funext y
    cases y <;> simp [up,offset,Nat.add_comm]
  rw [h]
  exact shifts (fixed 1)

def Silent (f : Col J U) := ∃ v, Ground v ∧ ∀ s e y, f s e y = v s e

def Moves (f : Col J U) := ∃ w, Cost w ∧ ∀ s e, f s e = offset (w s)

theorem unary {f : Col J U} (p : Safe f) : Silent f ∨ Moves f := by
  have h : Ground (fun s e => f s (e ∘ Nat.succ) (e 0)) :=
    ((p.rename Nat.succ).ap (coordinate 0)).good
  rcases h with k | ⟨j,w,c,k⟩
  · exact Or.inl ⟨fun _ _ => none,Or.inl (fun _ _ => rfl),fun s e y => k s (Powers.front y e)⟩
  · cases j with
    | zero => exact Or.inr ⟨w,c,fun s e => funext fun y => k s (Powers.front y e)⟩
    | succ j =>
      exact Or.inl ⟨_,Or.inr ⟨j,w,c,fun _ _ => rfl⟩,fun s e y => k s (Powers.front y e)⟩

end Matching.Adversary.Switch

/-! Three pointwise comparisons. Whenever p id shifts its input,
replacing a shift by its value at the current endpoint keeps success,
weakly decreases the count and does not introduce a new zero. -/
namespace Matching.Adversary.Switch

open Trim
open Powers (Model Tape offset offset_zero)

variable {J : Type}

def live : Order where
  R x y := x ≠ none → y ≠ none
  refl _ := id
  move := by
    intro n x y
    cases x <;> cases y <;> simp [offset]

def positive : Order where
  R x y := x = some 0 → y = some 0
  refl _ := id
  move := by
    intro n x y h
    cases n with
    | zero => rw [offset_zero,offset_zero]; exact h
    | succ n =>
      intro k
      cases x with
      | none => cases k
      | some m =>
        have e : n+1+m = 0 := Option.some.inj k
        omega

def smaller : Order where
  R x y := ∀ m, y = some m → ∃ n, x = some n ∧ n ≤ m
  refl := fun _ m e => ⟨m,e,Nat.le_refl _⟩
  move := by
    intro k x y h m e
    cases y with
    | none => cases e
    | some j =>
      obtain ⟨n,rfl,g⟩ := h j rfl
      exact ⟨k+n,rfl,(Option.some.inj e) ▸ Nat.add_le_add_left g k⟩

def blank : Tape := fun _ => none

theorem moving {v : Col J U} (r : Safe v) (k : v lo blank (some 0) ≠ none) : Moves v := by
  rcases unary r with ⟨a,h,g⟩|m
  · exfalso
    apply k
    erw [g]
    rcases h with h|⟨j,w,_,h⟩
    · exact h _ _
    · rw [h]; rfl
  · exact m

theorem zero_eval (m : Nat) : offset m (some 0) = some m := rfl

theorem lit {p : Model C} (h : related live C p p) (e : p id (some 0) ≠ none) (n : Nat) :
    p (offset n) (some 0) ≠ none ∧ p (fun _ => some n) (some 0) ≠ none := by
  constructor
  · have a : related live U id (offset n) := by
      intro x y u i
      have q : y ≠ none := u i
      cases y
      · exact (q rfl).elim
      · exact fun k => nomatch k
    exact h _ _ a _ _ (live.refl _) e
  · have a : related live U id (fun _ => some n) := fun _ _ _ _ k => nomatch k
    exact h _ _ a _ _ (live.refl _) e

theorem less {p : Model C} (h : related smaller C p p) {n a b : Nat}
    (l : p (fun _ => some n) (some 0) = some a)
    (r : p (offset n) (some 0) = some b) : a ≤ b := by
  have u : related smaller U (fun _ => some n) (offset n) := by
    intro x y _ m e
    cases y with
    | none => cases e
    | some i =>
      have k : n + i = m := Option.some.inj e
      exact ⟨n,rfl,by omega⟩
  obtain ⟨j,v,w⟩ := h _ _ u _ _ (smaller.refl (some 0)) b r
  exact (Option.some.inj (v.symm.trans l)) ▸ w

theorem stays {p : Model C} (h : related positive C p p) {d m : Nat}
    (k : p id (some 0) = some d)
    (l : p (fun _ => some (m+d)) (some 0) = some 0) :
    p (offset (m+d)) (some 0) = some 0 := by
  by_cases e : m+d = 0
  · have f : offset 0 = id := funext offset_zero
    erw [e,f,k,show d = 0 by omega]
  · have u : related positive U (fun _ => some (m+d)) (offset (m+d)) :=
      fun _ _ _ j => False.elim (e (Option.some.inj j))
    exact h _ _ u _ _ (positive.refl (some 0)) l

end Matching.Adversary.Switch

/-! An active switch recomputes p id at the current endpoint.
An inactive one uses the original endpoint. The extra test doubles
the result of the active action. -/
namespace Matching.Adversary.Switch

open Trim
open Powers (Model Tape offset offset_add dark nil)

variable {J : Type} {Γ : Ctx} {a : Ty}

def E : Tm Γ A :=
  .lam (.lam (.app (.var (.vs .vz)) (.lam (.app (.var (.vs .vz))
    (.app (.app (.var (.vs (.vs .vz))) (.lam (.var .vz))) (.var .vz))))))

def D : Tm Γ A :=
  .lam (.lam (.lam
    (let t := Tm.app (.app E (.var (.vs (.vs .vz)))) (.var (.vs .vz))
     .app t (.app t (.var .vz)))))

def action (j : J) : Run J → Tm Γ A
  | none => D
  | some v => if v j then E else N

def full (p : Model C) (f : Model U) : Model U :=
  p (fun y => f (p id y))

def short (p : Model C) (f : Model U) : Model U :=
  fun x => p (fun _ => f (p id x)) x

def toggle (j : J) (v w : Col J U) : Col J U
  | none, e, x => w boost e (w boost e x)
  | some s, e, x => if s j then w (some s) e x else v (some s) e x

theorem toggle_shift (j : J) {v w : Col J U} (a : Moves v) (b : Moves w)
    (m : ∀ s x y, v s blank (some 0) = some x → w s blank (some 0) = some y → x ≤ y)
    (z : ∀ s, v s blank (some 0) = some 0 → w s blank (some 0) = some 0) :
    Good U (toggle j v w) := by
  obtain ⟨c,l,h⟩ := a
  obtain ⟨d,k,g⟩ := b
  have a (s) : v s blank (some 0) = some (c s) := by erw [h]; rfl
  have b (s) : w s blank (some 0) = some (d s) := by erw [g]; rfl
  have le := fun s => m s _ _ (a s) (b s)
  have p (s) (e : c s = 0) : d s = 0 :=
    Option.some.inj ((b s).symm.trans (z s ((a s).trans (congrArg some e))))
  have eq : toggle j v w = fun s _ => offset (choose j c d s) := by
    funext s e x
    cases s with
    | none => change w boost e (w boost e x) = _; erw [g,offset_add]; rfl
    | some s => cases y : s j <;> simp [toggle,choose,h,g,y] <;> rfl
  rw [eq]
  exact (shifts (l.toggle j k le p)).good

theorem toggle_same (j : J) {v : Col J U} (h : Safe v) : Good U (toggle j v v) := by
  rcases unary h with ⟨w,_,p⟩|a
  · have e : toggle j v v = v := by
      funext s t x
      cases s with
      | none => exact (p boost t _).trans (p boost t _).symm
      | some s => simp [toggle]
    rw [e]
    exact h.good
  · exact toggle_shift j a a (fun _ _ _ i k =>
      Nat.le_of_eq (Option.some.inj (i.symm.trans k))) (fun _ h => h)

theorem closed (t : Tm [] a) : Safe (J := J) (fun _ _ => eval dark nil t) :=
  safe_term t (fun _ _ => nil) (fun i => nomatch i)

theorem is_shift {p : Col J C} {f : Col J U}
    (hp : Safe p) (x : Moves (fun s e => p s e id)) (y : Moves f)
    (l : Safe (a := U) (fun s e => short (p s e) (f s e)))
    (k : Safe (a := U) (fun s e => full (p s e) (f s e))) (j : J) :
    Good U (toggle j (fun s e => short (p s e) (f s e)) (fun s e => full (p s e) (f s e))) := by
  obtain ⟨d,_,g⟩ := x
  obtain ⟨m,_,w⟩ := y
  have a (s) : short (p s blank) (f s blank) (some 0) =
      p s blank (fun _ => some (m s + d s)) (some 0) := by
    unfold short
    dsimp only at g
    erw [w,g,zero_eval]
    rfl
  have b (s) : full (p s blank) (f s blank) = p s blank (offset (m s + d s)) := by
    unfold full
    congr 1
    funext t
    dsimp only at g
    erw [w,g,offset_add]
  have d0 (s) : p s blank id (some 0) = some (d s) := by
    dsimp only at g
    erw [g]; rfl
  have q := lit (hp.localRel lo blank live) (by erw [d0]; exact fun h => nomatch h) (m lo + d lo)
  have u := moving l (by dsimp only; erw [a]; exact q.2)
  have v := moving k (by dsimp only; erw [b]; exact q.1)
  apply toggle_shift j u v
  · intro s x y c r
    dsimp only at c r
    erw [a] at c
    erw [b] at r
    exact less (hp.localRel s blank smaller) c r
  · intro s c
    dsimp only at c ⊢
    erw [a] at c
    erw [b]
    exact stays (hp.localRel s blank positive) (d0 s) c

theorem handle (j : J) {p : Col J C} {f : Col J U} (hp : Safe p) (hf : Safe f) :
    Good U (toggle j (fun s e => short (p s e) (f s e)) (fun s e => full (p s e) (f s e))) := by
  have l : Safe (a := U) (fun s e => short (p s e) (f s e)) := ((closed N).ap hp).ap hf
  have k : Safe (a := U) (fun s e => full (p s e) (f s e)) := ((closed E).ap hp).ap hf
  have i : Safe (a := U) (J := J) (fun _ _ => id) := closed (.lam (.var .vz))
  rcases unary (hp.ap i) with ⟨_,_,a⟩|x
  · have eq : (fun s e => short (p s e) (f s e)) = (fun s e => full (p s e) (f s e)) := by
      funext s e y
      unfold short full
      congr 2
      funext z
      dsimp only at a
      erw [a,a]
    rw [eq]
    exact toggle_same _ k
  rcases unary hf with ⟨_,_,a⟩|y
  · have eq : (fun s e => short (p s e) (f s e)) = (fun s e => full (p s e) (f s e)) := by
      funext s e y
      unfold short full
      congr 2
      funext z
      erw [a,a]
    rw [eq]
    exact toggle_same _ k
  exact is_shift hp x y l k j

theorem action_safe (j : J) : Safe (fun s _ => eval dark nil (action j s)) := by
  refine ⟨fun s _ r => related_term r _ _ _ (fun i => nomatch i),?_⟩
  intro _ p r h ρ f u v
  have a := handle j ((Safe.mk r h).rename ρ) (Safe.mk u v)
  have eq : (fun s e => eval dark nil (action j s) (p s (e ∘ ρ)) (f s e)) =
      toggle j (fun s e => short (p s (e ∘ ρ)) (f s e))
        (fun s e => full (p s (e ∘ ρ)) (f s e)) := by
    funext s e y
    cases s with
    | none => rfl
    | some s => cases g : s j <;> simp only [action,toggle,g,ite_false,ite_true,
        Bool.false_eq_true] <;> rfl
  rw [eq]
  exact a

end Matching.Adversary.Switch

/-! Three diagonal observations force a fixed choice among independently
varying higher-order switches. An ordinary mixed assignment needs no
test of its own. -/
namespace Matching.Adversary.Switch

open Trim
open Powers (dark nil up observe recognize numeral)

variable {J : Type} {Γ : Ctx}

def Supply (σ : Run J → Sub Γ []) :=
  ∀ {a} (i : Var Γ a), Safe (fun s _ => eval dark nil (σ s i))

theorem measured (σ : Run J → Sub Γ []) (p : Supply σ) (t : Tm Γ C) :
    (∀ s, observe (sub (σ s) t) = none) ∨
    ∃ w, Cost w ∧ ∀ s, observe (sub (σ s) t) = some (w s) := by
  have k := safe_term t (fun s _ {_} i => eval dark nil (σ s i)) p
  have d : Ground (J := J) (fun s e =>
      eval dark (fun i => eval dark nil (σ s i)) t up (e 0)) :=
    ((k.ap next_safe).ap (coordinate 0)).good
  rcases d with q | ⟨i,w,h,q⟩
  · left
    intro s
    rw [observe,eval_sub]
    exact q s (fun _ => some 0)
  · right
    refine ⟨w,h,fun s => ?_⟩
    rw [observe,eval_sub]
    exact q s (fun _ => some 0)

theorem numeric (σ : Run J → Sub Γ []) (p : Supply σ) (t : Tm Γ C) {m : Nat}
    (a : Conv (sub (σ lo) t) (numeral m)) :
    ∃ w, Cost w ∧ w lo = m ∧ ∀ s, observe (sub (σ s) t) = some (w s) := by
  have l := recognize.mpr a
  rcases measured σ p t with h|⟨w,h,k⟩
  · rw [h] at l; cases l
  · exact ⟨w,h,Option.some.inj ((k _).symm.trans l),k⟩

theorem interval (σ : Run J → Sub Γ []) (p : Supply σ) (t : Tm Γ C)
    {m n : Nat} (a : Conv (sub (σ lo) t) (numeral m))
    (b : Conv (sub (σ hi) t) (numeral n)) (u : J → Bool) :
    ∃ k, m ≤ k ∧ k ≤ n ∧ Conv (sub (σ (some u)) t) (numeral k) := by
  obtain ⟨w,h,r,k⟩ := numeric σ p t a
  have q := Option.some.inj ((k _).symm.trans (recognize.mpr b))
  subst m n
  exact ⟨_,h.lower u,h.upper u,recognize.mp (k _)⟩

theorem forced (σ : Run J → Sub Γ []) (p : Supply σ) (t : Tm Γ C)
    (a : Conv (sub (σ lo) t) one)
    (b : Conv (sub (σ hi) t) two)
    {m : Nat} (c : Conv (sub (σ boost) t) (numeral m)) (d : m ≤ 4) :
    m = 4 ∧ ∃ j, ∀ u, Conv (sub (σ (some u)) t) (scale (u j)) := by
  obtain ⟨w,h,l,k⟩ := numeric σ p t (m := 1) a
  have q : w hi = 2 := Option.some.inj ((k _).symm.trans (recognize.mpr b))
  have r := Option.some.inj ((k _).symm.trans (recognize.mpr c))
  subst m
  obtain ⟨m,j,e⟩ := h.small l (Nat.le_of_eq q.symm) d
  refine ⟨m,j,fun u => ?_⟩
  have x := recognize.mp (k (some u))
  rw [e] at x
  cases f : u j <;> rw [f] at x <;> exact x

def slots : Nat → Ctx
  | 0 => []
  | n+1 => A :: slots n

def fill : {n : Nat} → (Fin n → J) → Run J → Sub (slots n) []
  | 0, _, _ => empty
  | n+1, f, s => push (action (f 0) s) (fill (n := n) (fun i => f i.succ) s)

theorem fill_safe {n : Nat} (f : Fin n → J) : Supply (fill f) := by
  induction n with
  | zero => intro _ i; cases i
  | succ n ih =>
    intro _ i
    cases i with
    | vz => exact action_safe _
    | vs j => exact ih (fun i => f i.succ) j

theorem three_tests {n : Nat} (t : Tm (slots n) C)
    (a : Conv (sub (fill id lo) t) one)
    (b : Conv (sub (fill id hi) t) two)
    (c : Conv (sub (fill id boost) t) (numeral 4)) :
    ∃ j, ∀ u, Conv (sub (fill id (some u)) t) (scale (u j)) :=
  (forced _ (fill_safe id) t a b (m := 4) c (Nat.le_refl _)).2

theorem witness (s : Run Unit) :
    Conv (Γ := []) (.app (action () s) two)
      (match s with
       | none => numeral 4
       | some u => scale (u ())) := by
  cases s with
  | none => exact conv_iff.mpr rfl
  | some u =>
    cases h : u () <;> simp only [action,h,ite_true,ite_false,Bool.false_eq_true] <;>
      exact conv_iff.mpr rfl

end Matching.Adversary.Switch

/-! Two independent banks of switches. Three corner observations
can force one coordinate of the first bank, even as the second
bank varies freely. -/
namespace Matching.Adversary.Switch

variable {J : Type}

def Curve (v : Run J → Option Nat) :=
  (∀ s, v s = none) ∨ ∃ w, Cost w ∧ ∀ s, v s = some (w s)

theorem Curve.has {v : Run J → Option Nat} (h : Curve v) {r : Run J} {n : Nat}
    (e : v r = some n) : ∃ w, Cost w ∧ w r = n ∧ ∀ s, v s = some (w s) := by
  rcases h with k|⟨w,c,k⟩
  · rw [k] at e; cases e
  · exact ⟨w,c,Option.some.inj ((k _).symm.trans e),k⟩

theorem Curve.rises {v : Run J → Option Nat} (h : Curve v) {m n : Nat}
    (e : v lo = some m) (f : v hi = some n) : m ≤ n := by
  obtain ⟨w,c,r,k⟩ := h.has e
  have q := Option.some.inj ((k _).symm.trans f)
  exact r ▸ q ▸ c.lower _

theorem Curve.flat {v : Run J → Option Nat} (h : Curve v) {m : Nat}
    (e : v lo = some m) (f : v hi = some m) (s : J → Bool) : v (some s) = some m := by
  obtain ⟨w,c,r,k⟩ := h.has e
  have q := Option.some.inj ((k _).symm.trans f)
  have a := c.lower s
  have b := c.upper s
  rw [k,show w (some s) = m by omega]

theorem Curve.project {v : Run J → Option Nat} (h : Curve v) {m n : Nat}
    (e : v lo = some 1) (f : v hi = some m) (g : v boost = some n)
    (p : 2 ≤ m) (q : n ≤ 4) : ∃ j, ∀ s, v (some s) = some (level (s j)) := by
  obtain ⟨w,c,r,k⟩ := h.has e
  have a := Option.some.inj ((k _).symm.trans f)
  have b := Option.some.inj ((k _).symm.trans g)
  obtain ⟨_,j,u⟩ := c.small r (by omega) (by omega)
  exact ⟨j,fun s => by rw [k,u]⟩

theorem grid (v : Run J → Run J → Option Nat)
    (rows : ∀ x, Curve (v x)) (cols : ∀ y, Curve (fun s => v s y))
    (p : v lo hi = some 1) (q : v hi lo = some 2) (r : v boost hi = some 4) :
    ∃ j, ∀ s t, v (some s) (some t) = some (level (s j)) := by
  obtain ⟨a,c,x,e⟩ := (rows lo).has p
  obtain ⟨b,d,y,f⟩ := (rows hi).has q
  obtain ⟨g,k,z,h⟩ := (rows boost).has r
  have low : v lo lo = some 1 := by
    have le : a lo ≤ a hi := c.lower _
    have nz : a lo ≠ 0 := fun m => by have := c.zero m hi; omega
    rw [e,show a lo = 1 by omega]
  have left : g lo ≤ 4 := by have l : g lo ≤ g hi := k.lower _; omega
  have right : 2 ≤ b hi := by have l : b lo ≤ b hi := d.lower _; omega
  obtain ⟨i,l⟩ := (cols lo).project low q (h lo) (Nat.le_refl _) left
  obtain ⟨j,u⟩ := (cols hi).project p (f hi) r right (Nat.le_refl _)
  have eq : i = j := by
    classical
    apply Classical.byContradiction
    intro ne
    let s : J → Bool := fun a => decide (i = a)
    have a := (rows (some s)).rises (l s) (u s)
    simp [s,level,ne] at a
  subst j
  exact ⟨i,fun s t => (rows (some s)).flat (l s) (u s) t⟩

end Matching.Adversary.Switch

/-! A higher-order Boolean input. Three homogeneous tests, including
one doubled test, force projection on all independent Boolean inputs. -/
namespace Matching.Adversary.Switch

open Trim Hidden
open Powers (dark nil observe recognize numeral)

variable {J : Type} {Γ : Ctx} {n : Nat}

def pair : Tm Γ (A ⇒ A ⇒ B) :=
  .lam (.lam (.lam (.lam (.lam (.app
    (.app (.var (.vs (.vs (.vs (.vs .vz))))) (.var (.vs (.vs .vz))))
    (.app (.app (.var (.vs (.vs (.vs .vz)))) (.var (.vs .vz))) (.var .vz)))))))

def make (l r : Tm Γ A) : Tm Γ B := .app (.app pair l) r

def flag (b : Bool) : Tm Γ B := if b then make E N else make N E

def extra : Tm Γ B := make D E

def vector : {n : Nat} → (Fin n → Tm [] B) → Sub (inputs n []) []
  | 0, _ => empty
  | n+1, f => push (f 0) (vector (n := n) (fun i => f i.succ))

def board (n : Nat) (s t : Run (Fin n)) : Sub (inputs n []) [] :=
  vector (fun i => make (action i s) (action i t))

theorem safe_vector (f : Fin n → Run J → Tm [] B)
    (p : ∀ j, Safe (fun s _ => eval dark nil (f j s))) :
    Supply (fun s => vector (fun i => f i s)) := by
  induction n with
  | zero => intro _ i; cases i
  | succ n ih =>
    intro _ i
    cases i with
    | vz => exact p 0
    | vs i => exact ih (fun j => f j.succ) (fun j => p j.succ) i

theorem rows (s : Run (Fin n)) : Supply (board n s) :=
  safe_vector (fun i t => make (action i s) (action i t))
    (fun i => ((closed pair).ap (closed _)).ap (action_safe i))

theorem cols (t : Run (Fin n)) : Supply (fun s => board n s t) :=
  safe_vector (fun i s => make (action i s) (action i t))
    (fun i => ((closed pair).ap (action_safe i)).ap (closed _))

def response (v : Tm (inputs n []) C) (q : Tm [] B) := sub (vector (fun _ => q)) v

def calibrated (v : Tm (inputs n []) C) :=
  Conv (response v (flag false)) one ∧
  Conv (response v (flag true)) two ∧
  Conv (response v extra) (numeral 4)

theorem free_sides (v : Tm (inputs n []) C) (p : calibrated v) :
    ∃ i : Fin n, ∀ s t, Conv (sub (board n (some s) (some t)) v) (scale (s i)) := by
  let read := fun s t => observe (sub (board n s t) v)
  have a : read lo hi = some 1 := recognize.mpr p.1
  have b : read hi lo = some 2 := recognize.mpr p.2.1
  have c : read boost hi = some 4 := recognize.mpr p.2.2
  obtain ⟨i,h⟩ := grid read (fun s => measured _ (rows s) v)
    (fun t => measured _ (cols t) v) a b c
  refine ⟨i,fun s t => ?_⟩
  have k := recognize.mp (h s t)
  cases e : s i <;> rw [e] at k <;> exact k

def assign (u : Fin n → Bool) := @vector n (fun i => flag (u i))

theorem honest (v : Tm (inputs n []) C) (p : calibrated v) :
    ∃ i : Fin n, ∀ u, Conv (sub (assign u) v) (scale (u i)) := by
  obtain ⟨i,h⟩ := free_sides v p
  refine ⟨i,fun u => ?_⟩
  have eq : (fun j => flag (Γ := []) (u j)) =
      (fun j => make (action j (some u)) (action j (some (fun k => !u k)))) := by
    funext j
    cases e : u j <;> simp [flag,action,e]
  unfold assign
  rw [eq]
  exact h _ _

def readBit : Tm (inputs 1 []) C := .app (.app (.var .vz) two) one

theorem compute (l r : Tm Γ A) (s t : Tm Γ C) :
    Conv (.app (.app (make l r) s) t) (Powers.join (.app l s) (.app r t)) := by
  apply by_eval
  intro e
  rfl

theorem pass (l r : Tm [] A) (z : Tm [] C) (p : Conv (.app l two) z)
    (q : Conv (.app r one) one) : Conv (.app (.app (make l r) two) one) z := by
  apply (compute _ _ _ _).trans
  apply (Conv.app (Conv.app (Conv.refl _) p) q).trans
  apply by_eval
  intro e
  rfl

theorem possible : calibrated readBit := by
  have p : Conv (Γ := []) (.app E one) one := conv_iff.mpr rfl
  have q : Conv (Γ := []) (.app N one) one := conv_iff.mpr rfl
  exact ⟨pass N E one (conv_iff.mpr rfl) p,pass E N two (conv_iff.mpr rfl) q,
    pass D E (numeral 4) (witness none) p⟩

end Matching.Adversary.Switch

/-! The two ordinary inputs and the calibration input are mutually
invisible to terminal observations. The extra test itself has to be
structured. -/
namespace Matching.Adversary.Switch

open Trim Hidden
open Cellular (Tracks value Real)

variable {Γ : Ctx} {n : Nat} {a : Ty}

theorem route (f : Cellular.D U) :
    (∃ b, ∀ y, f.val y = b) ∨ f.val = id := by
  rcases Adversary.choose f.property with ⟨b,h⟩ | ⟨i,h⟩
  · exact Or.inl ⟨b,fun y => h (fun _ => y)⟩
  · exact Or.inr (funext fun y => h (fun _ => y))

def Shadow (t : Tm Γ A) :=
  ∀ c v (p : Cellular.D C) (f : Cellular.D U) (x : Cellular.D o),
    value c t v p.val f.val x.val = p.val f.val x.val

theorem short_shadow : Shadow (N (Γ := Γ)) :=
  fun c _ p f x => same_bits c (Cellular.add f (Cellular.add x (Cellular.add p Cellular.nil)))
    Trim.body

theorem full_shadow : Shadow (E (Γ := Γ)) := by
  intro c v p f x
  let i : Cellular.D U := Cellular.evalD (.lam (.var .vz)) Cellular.nil
  let h : Cellular.D U := ⟨p.val id,p.property.ap i.property⟩
  change p.val (fun y => f.val (h.val y)) x.val = _
  rcases route h with ⟨b,w⟩|w
  · have e : (fun y => f.val (h.val y)) = (fun _ => f.val (h.val x.val)) := by
      funext y
      erw [w,w]
    rw [e]
    exact short_shadow c v p f x
  · erw [w]; rfl

theorem double_shadow : Shadow (D (Γ := Γ)) := by
  intro c v p f x
  have q : value c E v p.val f.val = p.val f.val :=
    funext fun y => full_shadow c v p f ⟨y,Real.bit _ _⟩
  change value c E v p.val f.val (value c E v p.val f.val x.val) = _
  rw [q]
  exact (same_bits c (Cellular.add
    (⟨p.val f.val,p.property.ap f.property⟩ : Cellular.D U) (Cellular.add x Cellular.nil))
    Trim.twice).symm

theorem track {s t : Tm Γ A} (p : Shadow s) (q : Shadow t) : Tracks s t := by
  intro i c v w h x y r f g k a b m
  rw [p c v x f a,q c w y g b]
  exact r f g k a b m

theorem pair_tracks {s t u v : Tm Γ A} (a : Shadow s) (b : Shadow t)
    (c : Shadow u) (d : Shadow v) : Tracks (make s t) (make u v) :=
  Branch.apply_tracks (Branch.apply_tracks (Branch.same _) (track a c)) (track b d)

theorem shadow (s t : Option Bool) :
    Tracks (Γ := Γ) (s.elim extra flag) (t.elim extra flag) := by
  have all (b : Option Bool) : ∃ x y : Tm Γ A, Shadow x ∧ Shadow y ∧ b.elim extra flag = make x y := by
    cases b with
    | none => exact ⟨_,_,double_shadow,full_shadow,rfl⟩
    | some b =>
      cases b
      · exact ⟨_,_,short_shadow,full_shadow,rfl⟩
      · exact ⟨_,_,full_shadow,short_shadow,rfl⟩
  obtain ⟨_,_,p,q,h⟩ := all s
  obtain ⟨_,_,r,u,g⟩ := all t
  rw [h,g]
  exact pair_tracks p q r u

def coded (s : Fin n → Option Bool) : Sub (inputs n []) [] :=
  vector (fun i => (s i).elim extra flag)

theorem better (s t : Fin n → Option Bool) : Cellular.Better (coded s) (coded t) := by
  induction n with
  | zero => intro _ i; cases i
  | succ n ih =>
    intro _ i
    cases i with
    | vz => exact shadow _ _
    | vs j => exact ih (fun i => s i.succ) (fun i => t i.succ) j

theorem indistinguishable (s t : Fin n → Option Bool) (v : Tm (inputs n []) a)
    (p : Cellular.terminal (nf (sub (coded s) v)) = true) :
    Conv (sub (coded s) v) (sub (coded t) v) :=
  conv_iff.mpr (Cellular.observed _ _ (Cellular.better_term (better s t) v) p)

end Matching.Adversary.Switch

/-! Without the third test one may compute any Boolean function
that agrees on the two constant assignments. -/
namespace Matching.Adversary.Switch

open Trim Hidden

variable {n : Nat} {Γ : Ctx}

theorem left_eval (b : Bool) : Conv (Γ := Γ) (.app E (scale b)) (scale b) := by
  cases b <;> exact conv_iff.mpr rfl

theorem right_eval (b : Bool) : Conv (Γ := Γ) (.app N (scale b)) one := by
  cases b <;> exact conv_iff.mpr rfl

theorem selects (a b c : Bool) :
    Conv (Γ := Γ) (.app (.app (flag a) (scale b)) (scale c))
      (scale (if a then b else c)) := by
  cases a with
  | false =>
    apply (compute N E _ _).trans
    exact (Conv.app (Conv.app (Conv.refl _) (right_eval b)) (left_eval c)).trans
      (by apply by_eval; intro e; rfl)
  | true =>
    apply (compute E N _ _).trans
    exact (Conv.app (Conv.app (Conv.refl _) (left_eval b)) (right_eval c)).trans
      (by apply by_eval; intro e; rfl)

theorem strip (u : Fin (n+1) → Bool) (t : Tm (inputs n []) C) :
    sub (assign u) (ren shift t) = sub (assign (fun i : Fin n => u i.succ)) t :=
  sub_ren t shift (assign u)

theorem table (P : (Fin n → Bool) → Bool) (u : Fin n → Bool) :
    Conv (sub (assign u) (compile P)) (scale (!(P u))) := by
  induction n with
  | zero =>
    have e : u = Fin.elim0 := by funext i; exact Fin.elim0 i
    subst u
    rw [compile]
    cases (P Fin.elim0) <;> exact .refl _
  | succ n ih =>
    let v : Fin n → Bool := fun i => u i.succ
    have hp := ih (fun z => P (prepend true z)) v
    have hn := ih (fun z => P (prepend false z)) v
    rw [compile,sub,sub,strip,strip]
    refine (Conv.app (Conv.app (.refl _) hp) hn).trans ?_
    refine (selects (u 0) (!(P (prepend true v))) (!(P (prepend false v)))).trans ?_
    have e : prepend (u 0) v = u := by
      funext i
      cases i using Fin.cases <;> rfl
    cases r : u 0 <;> rw [r] at e <;> simp only [Bool.false_eq_true,ite_false,ite_true,e] <;>
      exact .refl _

theorem two_only (P : (Fin n → Bool) → Bool)
    (l : P (fun _ => false) = false) (h : P (fun _ => true) = true) :
    ∃ v : Tm (inputs n []) C, Conv (response v (flag false)) one ∧
      Conv (response v (flag true)) two ∧ ∀ u, Conv (sub (assign u) v) (scale (P u)) := by
  let v := compile (fun u => !(P u))
  have p (u) : Conv (sub (assign u) v) (scale (P u)) := by
    simpa only [v,Bool.not_not] using table (fun u => !(P u)) u
  refine ⟨v,?_,?_,p⟩
  · have e := p (fun _ => false)
    rw [l] at e
    exact e
  · have e := p (fun _ => true)
    rw [h] at e
    exact e

end Matching.Adversary.Switch
