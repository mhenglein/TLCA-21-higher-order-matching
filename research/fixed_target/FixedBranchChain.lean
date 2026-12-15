import FixedBranch

/-! # Positive witnesses for the unary state tests

This changes the state type in Tsukada's Chain and ChainSemantics.
On arbitrary old columns the lifted witness projects back to his
canonical term. On Depth it forwards the state without re-encoding. -/
namespace HOM.Unary
open GroundConversion TypedSpines
variable {g : List Ty} {t : Ty} {L I : Type}

def receiver : (ls : List L) → Var (rest ls) F
  | [] => .z
  | _ :: ls => .s (receiver ls)

def slot [DecidableEq L] (l : L) : (ls : List L) → l ∈ ls → Var (rest ls) E
  | [], h => False.elim (List.not_mem_nil h)
  | i :: ls, h =>
    if e : l = i then .z else .s (slot l ls ((List.mem_cons.mp h).resolve_left e))

abbrev site (g : List Ty) := U :: U :: U :: U :: B :: g
def shift : Ren g (site g) := fun i => i.s.s.s.s.s
def state : Term (site g) B := .var (.s (.s (.s (.s .z))))
def fields (j : Channel) : Term (site g) U :=
  j.get (.var (.s (.s (.s .z)))) (.var (.s (.s .z))) (.var (.s .z)) (.var .z)

def write (r : Term g F) (d : Term g B) (u : Channel → Term g U) : Term g .o :=
  .app (.app (.app (.app (.app r d) (u .o)) (u .v)) (u .u)) (u .r)

def build [DecidableEq I] (ws : Channel → List I) (lab : I → L) :
    (nodes : List I) → {g : List Ty} → (L → Var g E) → Var g F → Term g B →
    (I → Channel → Term g U) → Term g .o
  | [], _, _, r, k, fs => write (.var r) k (fun w => wrapWord (ws w) (fun i => fs i w))
  | i :: is, _, us, r, k, fs =>
    .app (.app (.var (us (lab i))) k)
      (.lam (.lam (.lam (.lam (.lam (build ws lab is (fun l => shift (us l)) (shift r)
        state (override (fun j w => ren (fs j w) shift) i fields)))))))

variable [DecidableEq I] [DecidableEq L]

def model (ls : List L) (all : ∀ l, l ∈ ls) (b : BiOrder I L) : Term [] (X ls) :=
  bind (B :: rest ls) [] (fun _ v =>
    build b.words b.label b.physical (fun l => v (.s (slot l ls (all l)))) (v (.s (receiver ls)))
      (.var (v .z)) (fun _ _ => identU))

def play (u : L → Val E) (r : Val F) (lab : I → L) (ws : Channel → List I) :
    List I → Val B → (I → RawSlots) → Nat
  | [], k, fs =>
    let w := fun j => compose (ws j) (fun i => fs i j)
    r k (w .o) (w .v) (w .u) (w .r)
  | i :: is, k, fs =>
    u (lab i) k (fun s o v a t => play u r lab ws is s (override fs i (fun w => w.get o v a t)))

omit [DecidableEq L] in
theorem build_ev (ws : Channel → List I) (lab : I → L) (ns : List I)
    (us : L → Var g E) (r : Var g F) (k : Term g B) (fs : I → Channel → Term g U) (e : Env g) :
    ev (build ws lab ns us r k fs) e =
      play (fun l => e (us l)) (e r) lab ws ns (ev k e) (fun i w => ev (fs i w) e) := by
  induction ns generalizing g with
  | nil =>
    unfold build write play
    simp only [ev,wrapWord_value]
    rfl
  | cons i is ih =>
    unfold build play
    change e (us (lab i)) (ev k e) _ = e (us (lab i)) (ev k e) _
    apply congrArg
    funext s o v a t
    let z : Env (site g) := ext t (ext a (ext v (ext o (ext s e))))
    change ev (build _ _ is _ _ _ _) z = _
    rw [ih]
    apply congrArg
    funext j w
    by_cases h : j = i
    · subst j; simp only [override,ite_true,eq_self]; cases w <;> rfl
    · simp only [override,h,↓reduceIte]
      exact ev_ren _ _ _ e (fun _ => rfl)

omit [DecidableEq L] in
theorem new_receiver (ls : List L) (u : L → Val E) (r : Val F) :
    new ls u r (receiver ls) = r := by
  induction ls with
  | nil => rfl
  | cons i ls ih => exact ih

theorem new_slot (ls : List L) (u : L → Val E) (r : Val F) (l : L) (h : l ∈ ls) :
    new ls u r (slot l ls h) = u l := by
  induction ls with
  | nil => contradiction
  | cons i ls ih =>
    by_cases e : l = i
    · subst l; simp [slot,new,ext]
    · simp [slot,new,ext,e,ih]

theorem probe_model (ls : List L) (all : ∀ l, l ∈ ls) (b : BiOrder I L)
    (d : Val B) (u : L → Val E) (r : Val F) :
    probe ls (ev (model ls all b) emptyEnv) d u r =
      play u r b.label b.words b.physical d (fun _ _ => id) := by
  let body := fun e : Env (B :: rest ls) =>
    play (fun l => e (.s (slot l ls (all l)))) (e (.s (receiver ls))) b.label b.words
      b.physical (e .z) (fun _ _ => id)
  have m : ev (model ls all b) emptyEnv = curry (B :: rest ls) body := by
    apply curry_bind
    intro g ρ v e _
    exact build_ev _ _ _ _ _ _ _ _
  rw [m]
  change uncurry (B :: rest ls) (curry _ body) (ext d (new ls u r)) = _
  rw [uncurry_curry]
  simp only [body,ext,new_receiver,new_slot]

omit [DecidableEq L] in
theorem play_old (u : L → Val A) (r : Val R) (d : Val D)
    (lab : I → L) (ws : Channel → List I) (ns : List I) (k : Val D) (fs : I → RawSlots) :
    play (fun l => act (u l)) (see r) lab ws ns (send k) fs =
    run ⟨d,fun l => applyAlloc (u l),applyReader r⟩ lab ws ns k fs := by
  induction ns generalizing k fs with
  | nil => rfl
  | cons i is ih =>
    unfold play run act applyAlloc asCallback
    rw [retract]
    apply congrArg
    funext s o v a t
    exact ih _ _

theorem depth_model (ls : List L) (all : ∀ l, l ∈ ls) (b : BiOrder I L) (i : Branch) :
    depth ls (ev (model ls all b) emptyEnv) i accept = 1 := by
  unfold depth
  rw [probe_model]
  suffices ∀ ns : List I, ∀ fs : I → RawSlots,
      play (fun _ => ev straight emptyEnv) (ev finish emptyEnv) b.label b.words ns
        (ev (fire i) emptyEnv accept) fs = 1 from this _ _
  intro ns fs
  induction ns generalizing fs with
  | nil => cases i <;> rfl
  | cons _ _ ih => exact ih _


def lower (ls : List L) (x : Term [] (X ls)) : Term [] (Y ls) := .app (project ls) x

theorem test_model (ls : List L) (all : ∀ l, l ∈ ls) (b : BiOrder I L)
    (d : Val D) (u : L → Val A) (r : Val R) :
    test ls (ev (lower ls (model ls all b)) emptyEnv) d u r =
      run ⟨d,fun l => applyAlloc (u l),applyReader r⟩ b.label b.words b.physical d
        (fun _ _ => id) := by
  rw [lower,ev,project_test,probe_model]
  exact play_old ..

theorem model_test (ls : List L) (all : ∀ l, l ∈ ls) (b : BiOrder I L) (q : Query L) :
    (q.row ls).Holds (lower ls (model ls all b)) ↔ (q.row ls).Holds (canonical ls all b) := by
  rw [holds,canonical_test,test_model]
  rfl

open TwoValued (check)

omit [DecidableEq I] [DecidableEq L] in
theorem check_bind (ts : List Ty) (g : List Ty)
    (v : ∀ {d}, Ren g d → Ren ts d → Term d .o)
    (h : ∀ {d} (r : Ren g d) (s : Ren ts d), check (v r s) = true) :
    check (bind ts g v) = true := by
  induction ts generalizing g with
  | nil => exact h _ _
  | cons _ _ ih => exact ih _ _ (fun _ _ => h _ _)

omit [DecidableEq I] [DecidableEq L] in
theorem check_word (xs : List I) (f : I → Term g U) (h : ∀ i, check (f i) = true) :
    check (wrapWord xs f) = true := by
  unfold wrapWord
  simp only [check]
  induction xs with
  | nil => rfl
  | cons i xs ih => exact TwoValued.check_app ((TwoValued.check_ren _ _).trans (h i)) ih

omit [DecidableEq L] in
theorem check_build (ws : Channel → List I) (lab : I → L) (ns : List I)
    (us : L → Var g E) (r : Var g F) (k : Term g B) (fs : I → Channel → Term g U)
    (hk : check k = true) (hf : ∀ i w, check (fs i w) = true) :
    check (build ws lab ns us r k fs) = true := by
  induction ns generalizing g with
  | nil =>
    have h (w : Channel) := check_word (ws w) (fun i => fs i w) (fun i => hf i w)
    exact TwoValued.check_app (TwoValued.check_app (TwoValued.check_app
      (TwoValued.check_app (TwoValued.check_app rfl hk) (h .o)) (h .v)) (h .u)) (h .r)
  | cons i ns ih =>
    unfold build
    apply TwoValued.check_app (TwoValued.check_app rfl hk)
    simp only [check]
    apply ih _ _ _ _ rfl
    intro j w
    by_cases e : j = i
    · subst j; cases w <;> simp only [override,ite_true,eq_self] <;> rfl
    · simp only [override,e,↓reduceIte,TwoValued.check_ren,hf]

theorem check_model (ls : List L) (all : ∀ l, l ∈ ls) (b : BiOrder I L) :
    check (model ls all b) = true := by
  apply check_bind
  intro g r v
  exact check_build _ _ _ _ _ _ _ rfl (fun _ _ => rfl)

omit [DecidableEq L] in
theorem check_project (ls : List L) : check (project (g := g) ls) = true := by
  have h (xs : List L) {d : List Ty} : check (projectRest (g := d) xs) = true := by
    induction xs generalizing d with
    | nil => rfl
    | cons l xs ih =>
      unfold projectRest
      exact TwoValued.check_app ih rfl
  unfold project
  exact TwoValued.check_app (h ls) rfl

end HOM.Unary
