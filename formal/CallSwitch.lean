import CallRoute

/-! All successful slots of one inside ground value have the same
code size. Plugging a constant function at the selected input gives a
test on which every member of Determined must disagree at one endpoint. -/
namespace Matching.CallHead

open Rows CallDemand CallCode

variable {F : Frame} {K : Sig} {d : Nat} {h : 2 ≤ d} {a b : Ty} {c : Code}

abbrev Codes := Fin 2 → Frame.PartialCode

def Uniform (s : Codes) :=
  ∀ n m u v, s 0 n = some u → s 1 m = some v → u.parts.length = v.parts.length

theorem leaves (s : Fin 2 → Nat) : Uniform (fun i _ => some (.var (s i))) := by
  intro _ _ _ _ x y
  cases x
  cases y
  rfl

theorem join {s r : Codes} (p : Uniform s) (q : Uniform r) (a : Ty) :
    Uniform (fun i n => Frame.combine a (s i n) (r i n)) := by
  intro n m u v x y
  dsimp only at x y
  cases e : s 0 n <;> rw [e] at x
  · contradiction
  cases w : r 0 n <;> rw [w] at x
  · contradiction
  cases i : s 1 m <;> rw [i] at y
  · contradiction
  cases j : r 1 m <;> rw [j] at y
  · contradiction
  cases x
  cases y
  simp only [Code.parts,List.length_cons,List.length_append,p _ _ _ _ e i,q _ _ _ _ w j]

def two (F : Frame) (h : 2 ≤ d) : System F.Base d where
  Obj := Unit
  n _ := 2
  small _ := h
  step _ _ r := r = id
  refl _ := rfl
  trans := by intros; subst_vars; rfl
  ground _ _ v := Uniform (fun i => F.read (v i))
  pull := by intro _ _ r _ _ e z; change r = id at e; subst r; exact z

theorem sizes (F : Frame) (h : 2 ≤ d) (a : Ty) :
    (∀ v, Lift (two F h) a () v → Uniform (fun i => (F.view a).down (v i))) ∧
    (∀ s, Uniform s → Lift (two F h) a () (fun i => (F.view a).up (s i))) := by
  induction a with
  | atom i =>
    refine ⟨fun _ w => w,?_⟩
    intro s z n m u v e w
    exact z n m u v ((F.clipped _ _ _).mp e).2.1 ((F.clipped _ _ _).mp w).2.1
  | arr a b ia ib =>
    constructor
    · intro v p n m u w e g
      simp only [Frame.view] at e g
      obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp g
      let s : Fin 2 → Nat := fun i => if i = 0 then n else m
      have z := ib.1 _ (invoke p (ia.2 _ (leaves s)))
      simp only [Code.parts,List.length_cons]
      exact congrArg Nat.succ (z (n+1) (m+1) x y hx hy)
    · intro s z t r e x p
      change r = id at e
      subst r
      exact ib.2 _ (join z (ia.1 _ p) a)

theorem uniform {i : Nat} {v : F.Value (.atom i)} (x : Inside F K h (.atom i) v) :
    Uniform (fun _ => F.read v) := by
  have ok : Respects (two F h) K F.interp := by
    intro a j _ _
    apply (sizes F h a).2 (fun _ _ => some (.con j))
    intro n m u w e z
    cases e
    cases z
    rfl
  exact at_system x _ ok (fun a j _ => (sizes F h a).2 _ (leaves (fun _ => j))) ()

abbrev Base (F : Frame) := Fin F.limit → F.Cell

def constant (F : Frame) (x : Base F) : (a : Ty) → F.Value a
  | .atom _ => x
  | .arr _ t => fun _ => constant F x t

theorem constant_inside {x : Base F} (v : Inside F K h (.atom b.result) x) :
    Inside F K h b (constant F x b) := by
  induction b with
  | atom => exact v
  | arr a b _ ih =>
    apply Der.lam
    intro m hm r u
    exact reindex (z := (probes F h).add hm r u) (ih v) r (fun e => .old e)

theorem constant_ask (x : Base F) (r : Query F b) :
    ask F b (constant F x b) r = F.read x (slot F b r) := by
  induction b with
  | atom => rfl
  | arr _ _ _ ih => exact ih _

def fill (F : Frame) (n : Nat) : (a : Ty) → Query F a
  | .atom _ => n
  | .arr b a => ((F.view b).up (fun _ => some (.var 0)), fill F n a)

def plug (F : Frame) (n : Nat) (x : Base F) : {b a : Ty} → Pick b a → Query F a
  | b, .arr _ a, .first => (constant F x b, fill F n a)
  | _, .arr t _, .next k => ((F.view t).up (fun _ => some (.var 0)), plug F n x k)

theorem filled {n : Nat} (w : n < F.limit) (a : Ty) (K : Sig) (h : 2 ≤ d) :
    Valid F K h a (fill F n a) ∧ slot F a (fill F n a) = n := by
  induction a with
  | atom => exact ⟨w,rfl⟩
  | arr _ _ _ ih => exact ⟨⟨probe _ _ _ _ _,ih.1⟩,ih.2⟩

theorem plugged {n : Nat} (k : Pick b a) {x : Base F}
    (v : Inside F K h (.atom b.result) x) (w : n < F.limit) :
    Valid F K h a (plug F n x k) ∧ slot F a (plug F n x k) = n ∧
      get F k (plug F n x k) = constant F x b := by
  induction k with
  | @first a =>
    obtain ⟨u,z⟩ := filled w a K h
    exact ⟨⟨constant_inside v,u⟩,z,rfl⟩
  | next _ ih => exact ⟨⟨probe _ _ _ _ _,ih.1⟩,ih.2⟩

theorem identity {k : Pick b a} {f : F.Value a} {u : Query F a → Query F b}
    (p : Route F K h a f b k u) {x : Base F} (v : Inside F K h (.atom a.result) x)
    {n : Nat} (w : n < F.limit) : ask F a f (plug F n x k) = F.read x n := by
  obtain ⟨z,s,r⟩ := plugged k (show Inside F K h (.atom b.result) x by rw [p.1]; exact v) w
  obtain ⟨_,t,e⟩ := p.2.1 _ z
  rw [← e,r,constant_ask,t,s]

theorem short {z : Code} (m : z ∈ c.parts) (ne : z ≠ c) :
    z.parts.length < c.parts.length := by
  cases c with
  | var | con => exact (ne (List.mem_singleton.mp m)).elim
  | lam b =>
    have u := part_le ((List.mem_cons.mp m).resolve_left ne)
    exact Nat.lt_succ_of_le u
  | app a f x =>
    rcases List.mem_append.mp ((List.mem_cons.mp m).resolve_left ne) with r | r <;>
      simp only [Code.parts,List.length_cons,List.length_append] <;>
      have := part_le r <;> omega

theorem agreement {x y : Base F} {n : Nat} (k : Pick b a)
    (hit : ∀ m z, F.read x m = some z → z.parts.length = c.parts.length)
    (blank : ∀ m, F.read y m = none) (K : Sig) (h : 2 ≤ d) :
    SameParts F K h c a (plug F n x k) (plug F n y k) := by
  induction k with
  | first =>
    intro t f g p q _ z m ne
    cases p with
    | first =>
      change ask F b (constant F x b) q = some z ↔ ask F b (constant F y b) q = some z
      rw [constant_ask,constant_ask,blank]
      exact iff_of_false (fun e => Nat.ne_of_lt (short m ne) (hit _ _ e)) (by intro eq; cases eq)
    | next u =>
      have eq : ∀ {a b} {r : Query F a} {x y}, Pair F a r r b x y → x = y := by
        intro a b r x y v
        induction a with
        | atom => cases v
        | arr _ _ _ ih =>
          cases v with
          | first => rfl
          | next u => exact ih u
      rw [eq u]
  | next _ ih =>
    intro t f g p q v z m ne
    cases p with
    | first => exact Iff.rfl
    | next u => exact ih u q v z m ne


theorem blank (F : Frame) (K : Sig) (h : 2 ≤ d) (i : Nat) :
    ∃ y : Base F, Inside F K h (.atom i) y ∧ ∀ m, F.read y m = none := by
  have fresh : ∀ l : List Code, ∃ n, ∀ m, n ≤ m → Code.var m ∉ l := by
    intro l
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons t _ ih =>
      obtain ⟨n,z⟩ := ih
      cases t with
      | var j =>
        refine ⟨max n (j+1),?_⟩
        intro m w
        have ne : m ≠ j := by omega
        simp [ne,z m (by omega)]
      | con | app | lam =>
        exact ⟨n,fun m w => by simp [z m w]⟩
  obtain ⟨n,v⟩ := fresh F.pool
  refine ⟨_,probe F K h (.atom i) n,?_⟩
  intro m
  change F.read (F.clip (fun _ => some (.var n))) m = none
  simp [Frame.read,Frame.clip,v n (Nat.le_refl _)]

theorem strict_miss {x y : Base F} {n : Nat}
    (k : Pick b a) (r : b.result = a.result)
    (vx : Inside F K h (.atom a.result) x) (vy : Inside F K h (.atom a.result) y)
    (hit : F.read x n = some c) (empty : ∀ m, F.read y m = none)
    {g : F.Value a} (good : Determined F K h a g) :
    ¬ (ask F a g (plug F n x k) = some c ∧ ask F a g (plug F n y k) ≠ some c) := by
  have w : n < F.limit := by
    by_cases z : n < F.limit
    · exact z
    · simp [Frame.read,z] at hit
  have m : c ∈ F.pool := by
    simp only [Frame.read,dite_eq_left w] at hit
    obtain ⟨z,_,e⟩ := Option.map_eq_some_iff.mp hit
    exact e ▸ z.property
  obtain ⟨u,ex,_⟩ := plugged k (show Inside F K h (.atom b.result) x by rw [r]; exact vx) w
  obtain ⟨v,ey,_⟩ := plugged k (show Inside F K h (.atom b.result) y by rw [r]; exact vy) w
  have same : SameParts F K h c a (plug F n x k) (plug F n y k) := agreement (n := n) k (fun i z hz => uniform vx i n z c hz hit) empty K h
  exact fun e => e.2 (good c m _ _ u v (ex.trans ey.symm) same e.1)

theorem inside_result {f : F.Value a} (p : Inside F K h a f) (q : Query F a)
    (v : Valid F K h a q) : Inside F K h (.atom a.result) (ground F a f q) := by
  induction a with
  | atom => exact p
  | arr _ _ _ ih => exact ih (inside_app p v.1) _ v.2

theorem separates {f : F.Value a} (p : Inside F K h a f) (bad : ¬ Determined F K h a f)
    (fit : (queries F a).length ≤ d) :
    ∃ b, ∃ k : Pick b a, b.result = a.result ∧
      ∃ n, n < F.limit ∧ ∃ c, ∃ x y : Base F, Inside F K h (.atom a.result) x ∧
        Inside F K h (.atom a.result) y ∧ F.read x n = some c ∧ (∀ m, F.read y m = none) ∧
        (∀ z, Inside F K h (.atom a.result) z → ask F a f (plug F n z k) = F.read z n) ∧
        ∀ g, Determined F K h a g →
          ¬ (ask F a g (plug F n x k) = some c ∧ ask F a g (plug F n y k) ≠ some c) := by
  obtain ⟨b,_,k,u,r⟩ := route p bad fit
  obtain ⟨c,_,q,_,v,_,_,_,hit,_,_⟩ := outside p bad
  rw [← at_slot] at hit
  have vx := inside_result p q v
  have w : slot F a q < F.limit := by
    by_cases z : slot F a q < F.limit
    · exact z
    · simp [Frame.read,z] at hit
  obtain ⟨y,vy,e⟩ := blank F K h a.result
  exact ⟨b,k,r.1,_,w,c,_,y,vx,vy,hit,e,fun _ z => identity r z w,
    fun _ g => strict_miss k r.1 vx vy hit e g⟩

end Matching.CallHead
