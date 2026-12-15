import FixedBranchChain

/-! # Extra equations for the original rows with a bare successor

The remaining original rows use only ground literals. These tests
supply the full counts for the exceptions, including the zero row. -/
namespace HOM.Unary
open GroundConversion TypedSpines
variable {g : List Ty} {t : Ty} {L I : Type}

inductive Guard
  | zero | scrub | ret (i : Branch) | wrap (i : Branch) | paid | mark
  deriving DecidableEq

def guards : List Guard :=
  [.zero,.scrub,.paid,.mark] ++ branches.flatMap (fun i => [.ret i,.wrap i])

theorem mem_guard (q : Guard) : q ∈ guards := by
  cases q with
  | ret i | wrap i => cases i <;> simp [guards,branches]
  | _ => simp [guards]

def Guard.shell : Guard → Term g (.arr H (.arr U .o))
  | .zero => stlc[fun h f => h f]
  | _ => stlc[fun h f => f a]

def Guard.root : Guard → Term g (.arr H D)
  | .scrub | .zero => stlc[fun h => botD]
  | .paid => .lam (pi .zero)
  | .ret i | .wrap i => .lam (pi i)
  | .mark => stlc[fun h x y z => h identU]

def Guard.alloc : Guard → Term g A
  | .zero => stlc[fun k cb => cb botD botU botU botU botU]
  | .scrub => stlc[fun k cb => cb botD identU identU identU identU]
  | .mark | .ret _ => Base.stateAlloc
  | .wrap i => stlc[fun k cb => cb k (fun z => meta!(marked i; k, z)) botU botU botU]
  | .paid =>
    stlc[fun k cb => cb k (fun z => cb (meta!(kappa .one; k)) botU (fun u => z) botU botU)
      identU botU botU]

def Guard.rd : Guard → Term g (.arr H (.arr .o R))
  | .zero => stlc[fun h z k o v u r => z]
  | .scrub => stlc[fun h z k o v u r => h (fun x => o (v (u (r x))))]
  | .ret _ => stlc[fun h z k o v u r => h (fun x => k x x x)]
  | .wrap _ => stlc[fun h z k o v u r => h o]
  | .paid => stlc[fun h z k o v u r => k (h o) (v a) a]
  | .mark => stlc[fun h z k o v u r => k a a a]

def ask : (ls : List L) → Term g (arrows (tail ls)) → Term g A → Term g R → Term g .o
  | [], v, _, r => .app v r
  | _ :: ls, v, a, r => ask ls (.app v a) a r

def askNew : (ls : List L) → Term g (arrows (rest ls)) → Term g E → Term g F → Term g .o
  | [], v, _, r => .app v r
  | _ :: ls, v, a, r => askNew ls (.app v a) a r

abbrev Pattern (ls : List L) := Ty.arr H (.arr (X ls) .o)

def extra (ls : List L) (q : Guard) : Term [] (Pattern ls) :=
  .lam (.lam (.app (.app q.shell (.var (.s .z))) (.lam
    (ask ls (.app (.app (project ls) (.var (.s .z))) (.app q.root (.var (.s (.s .z)))))
      q.alloc (.app (.app q.rd (.var (.s (.s .z)))) (.var .z))))))

def level (ls : List L) (i : Branch) : Term [] (Pattern ls) :=
  .lam (.lam (askNew ls (.app (.var .z) (.app (fire i) (.var (.s .z)))) straight finish))

def extras (ls : List L) := guards.map (extra ls) ++ branches.map (level ls)

def trial (ls : List L) (q : Guard) (v : Val (Y ls)) (h : Val H) :=
  ev q.shell emptyEnv h (fun z =>
    test ls v (ev q.root emptyEnv h) (fun _ => ev q.alloc emptyEnv) (ev q.rd emptyEnv h z))

theorem ask_ev (ls : List L) (v : Term g (arrows (tail ls))) (u : Term g A) (r : Term g R)
    (e : Env g) :
    ev (ask ls v u r) e =
    uncurry (tail ls) (ev v e) (old ls (fun _ => ev u e) (ev r e)) := by
  induction ls with
  | nil => rfl
  | cons l ls ih => exact ih (.app v u)

theorem new_ev (ls : List L) (v : Term g (arrows (rest ls))) (u : Term g E) (r : Term g F)
    (e : Env g) :
    ev (askNew ls v u r) e =
    uncurry (rest ls) (ev v e) (new ls (fun _ => ev u e) (ev r e)) := by
  induction ls with
  | nil => rfl
  | cons l ls ih => exact ih (.app v u)

theorem level_ev (ls : List L) (i : Branch) (h : Val H) (v : Val (X ls)) :
    ev (level ls i) emptyEnv h v = depth ls v i h := by
  unfold level
  simp only [ev,new_ev]
  cases i <;> rfl

theorem project_ev (ls : List L) (e : Env g) :
    ev (t := .arr (X ls) (.arr D (arrows (tail ls)))) (project ls) e =
    ev (project ls) emptyEnv := by
  have go (xs : List L) {c d : List Ty} (u : Env c) (v : Env d) :
      ev (projectRest xs) u = ev (projectRest xs) v := by
    induction xs generalizing c d with
    | nil => rfl
    | cons i xs ih =>
      funext x a
      exact congrFun (ih (ext a (ext x u)) (ext a (ext x v))) _
  funext x d
  exact congrFun (go ls (ext d (ext x e)) (ext d (ext x emptyEnv))) _

theorem extra_ev (ls : List L) (q : Guard) (h : Val H) (v : Val (X ls)) :
    ev (extra ls q) emptyEnv h v = trial ls q (ev (project ls) emptyEnv v) h := by
  unfold extra
  simp only [ev,ask_ev]
  simp only [project_ev (g := [.o,X ls,H])]
  cases q with
  | ret i | wrap i => cases i <;> rfl
  | _ => rfl


open TwoValued (check check_app)

theorem check_ask (ls : List L) (v : Term g (arrows (tail ls))) (u : Term g A) (r : Term g R)
    (h : check v = true) (a : check u = true) (b : check r = true) :
    check (ask ls v u r) = true := by
  induction ls with
  | nil => exact check_app h b
  | cons i ls ih => exact ih _ (check_app h a)

theorem check_level (ls : List L) (i : Branch) : check (level ls i) = true := by
  have newOk (xs : List L) {d : List Ty} (v : Term d (arrows (rest xs))) (h : check v = true) :
      check (askNew xs v straight finish) = true := by
    induction xs with
    | nil => exact check_app h rfl
    | cons l xs ih => exact ih _ (check_app h rfl)
  unfold level
  simp only [check]
  apply newOk
  cases i <;> rfl

theorem check_extra (ls : List L) (q : Guard) : check (extra ls q) = true := by
  have sh : check (q.shell (g := [X ls,H])) = true := by cases q <;> rfl
  have rt : check (q.root (g := [.o,X ls,H])) = true := by
    cases q with
    | wrap i | ret i => cases i <;> rfl
    | _ => rfl
  have ac : check (q.alloc (g := [.o,X ls,H])) = true := by
    cases q with
    | wrap i => cases i <;> rfl
    | _ => rfl
  have rd : check (q.rd (g := [.o,X ls,H])) = true := by cases q <;> rfl
  unfold extra
  exact check_app (check_app sh rfl)
    (check_ask ls _ _ _ (check_app (check_app (check_project ls) rfl) (check_app rt rfl))
      ac (check_app (check_app rd rfl) rfl))

theorem check_extras (ls : List L) (s : Term [] (Pattern ls)) (h : s ∈ extras ls) :
    check s = true := by
  rcases List.mem_append.mp h with a|a
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp a; exact check_extra ls q
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp a; exact check_level ls i

def Pass (ls : List L) (v : Term [] (X ls)) (h : Val H) :=
  ∀ s ∈ extras ls, ev s emptyEnv h (ev v emptyEnv) = 1

theorem pass_iff (ls : List L) (v : Term [] (X ls)) (h : Val H) :
    Pass ls v h ↔ (∀ q, trial ls q (ev (lower ls v) emptyEnv) h = 1) ∧
      ∀ i, depth ls (ev v emptyEnv) i h = 1 := by
  simp only [Pass,extras,List.forall_mem_append,List.forall_mem_map,extra_ev,level_ev]
  have bi (i : Branch) : i ∈ branches := by cases i <;> simp [branches]
  exact ⟨fun p => ⟨fun q => p.1 q (mem_guard q),fun i => p.2 i (bi i)⟩,
    fun p => ⟨fun q _ => p.1 q,fun i _ => p.2 i⟩⟩


/-- Every row outside the literal fragment is tested with a guard.
For the zero row use g itself to test the reader's fresh argument. -/
theorem original (ls : List L) (v : Term [] (X ls)) (p : Pass ls v charge)
    (q : Query L) (h : q ∈ Base.rows L) :
    (TwoValued.QueryOK q ∧ q.target = true) ∨ (q.row ls).Holds (lower ls v) := by
  obtain ⟨ok,levels⟩ := (pass_iff ls v charge).mp p
  have back : ((Base.shape false).row ls).Holds (lower ls v) := by
    rw [holds]
    exact Nat.succ.inj (ok .zero)
  have scrub : (Base.scrub.row ls).Holds (lower ls v) := (holds ..).mpr (ok .scrub)
  have paid : (Base.paid.row ls).Holds (lower ls v) := (holds ..).mpr (ok .paid)
  have ret (i : Branch) : ((Base.rm i).row ls).Holds (lower ls v) := by
    rw [holds]; have e := ok (.ret i); cases i <;> exact e
  have wrap (i : Branch) : ((Base.wrap i false).row ls).Holds (lower ls v) := by
    rw [holds]; have e := ok (.wrap i); cases i <;> exact e
  have hm (i : Branch) : ((Base.hm i).row ls).Holds (lower ls v) :=
    exact_hm ls v i (ok .mark) (levels i)
  have simple (q : Query L) (r : TwoValued.QueryOK q) (t : q.target = true) :
      (TwoValued.QueryOK q ∧ q.target = true) ∨ (q.row ls).Holds (lower ls v) := .inl ⟨r,t⟩
  simp only [Base.rows,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_cons,List.not_mem_nil,
    or_false] at h
  rcases h with ((((a|a)|a)|a)|a)|a
  · rcases a with rfl|rfl|rfl
    · exact .inr back
    · exact .inl ⟨⟨rfl,fun _ => rfl,rfl⟩,rfl⟩
    · exact .inr scrub
  · obtain ⟨i,_,rfl⟩ := a
    cases i <;> exact .inl ⟨⟨rfl,fun _ => rfl,rfl⟩,rfl⟩
  · rcases a with rfl|rfl|rfl|rfl <;> exact .inl ⟨⟨rfl,fun _ => rfl,rfl⟩,rfl⟩
  · obtain ⟨i,_,rfl|rfl|rfl⟩ := a
    · cases i <;> exact .inl ⟨⟨rfl,fun _ => rfl,rfl⟩,rfl⟩
    · exact .inr (ret i)
    · exact .inr (hm i)
  · obtain ⟨i,_,rfl|rfl⟩ := a
    · cases i <;> exact .inl ⟨⟨rfl,fun _ => rfl,rfl⟩,rfl⟩
    · exact .inr (wrap i)
  · rcases a with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr paid
    · exact simple _ nonempty_admissible.2 rfl
    · exact simple _ (sorted_admissible _).2 rfl
    · exact simple _ (sorted_admissible _).2 rfl
    · exact simple _ (sync_admissible _ _).2 rfl
    · exact simple _ (sync_admissible _ _).2 rfl

end HOM.Unary
