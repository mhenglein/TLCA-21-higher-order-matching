import QFWordCode

/-! # The actual matching problem, with one fifth-order unknown -/

namespace Matching.Adversary.Five

variable {Γ : Ctx} {a : Ty} {m : Nat} (M : Queue.Machine m)

abbrev GoalTy := unknown (ports M)
abbrev Only := [GoalTy M]
abbrev InRow (Γ : Ctx) := Gnd :: Un :: Γ

def specialize (t : Template a) : Piece (InRow Γ) a :=
  ap (ap (liftP t) (vr (.vs .vz))) (vr .vz)

def withInputs (e : Assignment Nats Γ) : Assignment Nats (InRow Γ) :=
  bindVal (a := Gnd) (0 : Nat) (bindVal (a := Un) Nat.succ e)

theorem specialize_value (e : Assignment Nats Γ) (t : Template a) :
    valP (withInputs e) (specialize t) = atCode t := by
  rw [specialize,val_ap,val_ap,val_lift]
  rfl

def feed (r : Row m) : (l : Alphabet M) → Piece (InRow Γ) (unknown l) → Piece (InRow Γ) OneChild
  | [], x => x
  | p :: t, x => feed r t (ap (a := portTy p) (b := unknown t) x (specialize (template M r p)))

def hole : Piece (InRow (Only M)) (GoalTy M) :=
  vr (.vs (.vs .vz)) (unknown_limit (ports M))

def row (r : Row m) : Piece (Only M) Ch :=
  absP (absP (ap (specialize (startCode M r)) (feed M r (ports M) (hole M))))

def factors := (rows m).map (fun r => (row M r).term)

def equation : Problem where
  unknowns := Only M
  result := Ch
  lhs := combine (factors M)
  rhs := Powers.numeral 2

theorem feed_value (e : Assignment Nats Γ) (r : Row m) (l : Alphabet M)
    (h : ∀ p ∈ l, Allows M p) (x : Piece (InRow Γ) (unknown l)) :
    valP (withInputs e) (feed M r l x) =
      enterAll (rowOps M r) l (valP (withInputs e) x) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [feed,ih (fun q hq => h q (.tail p hq)),enterAll]
    erw [val_ap,specialize_value,template_value M r p (h _ (.head _))]
    rfl

theorem row_value (e : Assignment Nats (Only M)) (r : Row m) :
    score e (row M r).term =
      rootValue M r (answer (rowOps M r) (ports M) (e .vz)) := by
  change valP (withInputs e) (ap (specialize (startCode M r))
    (feed M r (ports M) (hole M))) = _
  erw [val_ap,specialize_value,start_value,feed_value M e r (ports M) (fun _ => ports_sound M)]
  rfl

theorem solves_rows (σ : Sub (Only M) []) :
    Solves (equation M) σ ↔ ∀ r ∈ rows m,
      rootValue M r (answer (rowOps M r) (ports M) (eval failAt blank (σ .vz))) = 1 := by
  change Conv (sub σ (combine (factors M))) (Powers.numeral 2) ↔ _
  rw [equation_test,factors,List.forall_mem_map]
  simp only [row_value]

theorem solves_body (σ : Sub (Only M) []) (t : TreeBody M)
    (h : ∀ (o : Ops (Move m) (End M) Nat), o.bad = 3 → ∀ (p : Frame Nat) (b : B Nat),
      answer o (ports M) (eval failAt blank (σ .vz)) p b =
        run o (fun _ => p) (fun _ => b) void t) :
    Solves (equation M) σ ↔ Passes M t := by
  rw [solves_rows]
  unfold Passes reading
  have eq (r : Row m) :
      answer (rowOps M r) (ports M) (eval failAt blank (σ .vz)) =
      fun p b => run (rowOps M r) (fun _ => p) (fun _ => b) void t := by
    funext p b
    exact h _ (row_bad M r) p b
  simp only [eq]

theorem extract (h : Solvable (equation M)) : Queue.acceptsQueue M := by
  obtain ⟨σ,e⟩ := h
  obtain ⟨t,r⟩ := uniform_body (ports M) (σ .vz)
  exact controller_of_body (accepted_of_passes ((solves_body M σ t r).mp e))

theorem script_solves {w : Program M Unit} {plan : Trace M}
    (fit : Fits initial 1 w plan) (ok : Accepted M (script () w)) :
    Solves (equation M)
      (Matching.push (realizeScript w (ports_complete M)).term empty) := by
  have e := render_closed fit (ports_complete M)
  exact (solves_body M (Matching.push (realizeScript w (ports_complete M)).term empty)
    (script () w) (fun o _ => e o)).mpr (passes_of_witness ok)

theorem provide (h : Queue.acceptsQueue M) :
    ∃ X : Piece [] (GoalTy M), Solves (equation M) (Matching.push X.term empty) := by
  obtain ⟨w,_,fit,ok⟩ := witness_body h
  exact ⟨realizeScript w (ports_complete M),script_solves M fit ok⟩

theorem reduction : Queue.acceptsQueue M ↔ Solvable (equation M) :=
  ⟨fun h => by obtain ⟨_,e⟩ := provide M h; exact ⟨_,e⟩, extract M⟩

theorem open_reduction : Queue.acceptsQueue M ↔ OpenSolvable (equation M) :=
  (reduction M).trans (open_iff _).symm

end Matching.Adversary.Five
