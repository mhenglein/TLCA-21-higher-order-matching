import AdvCompute

/-! # Loading a bit string into a controller -/

/-! Preload a finite controller with a fixed binary queue word.  The fresh
    state enqueues one prescribed bit, while the dead state absorbs every
    malformed attempt.  Old controller states are shifted by two positions. -/
namespace Matching.Adversary.Run

open Source
open Queue
open Tree

def shiftState {m : Nat} (i : Fin m) : Fin (m + 2) :=
  Fin.succ (Fin.succ i)

def zeroState {m : Nat} : Fin (m + 2) := ⟨0, by omega⟩

def deadState {m : Nat} : Fin (m + 2) := ⟨1, by omega⟩

def twoCases {m : Nat} {X : Type} (fresh dead : X) (old : Fin m → X)
    (i : Fin (m + 2)) : X :=
  Fin.cases fresh (fun j => Fin.cases dead old j) i

@[simp]
theorem twoCases_zero {m : Nat} {X : Type} (fresh dead : X)
    (old : Fin m → X) : twoCases fresh dead old zeroState = fresh := rfl

@[simp]
theorem twoCases_dead {m : Nat} {X : Type} (fresh dead : X)
    (old : Fin m → X) : twoCases fresh dead old deadState = dead := rfl

@[simp]
theorem twoCases_shift {m : Nat} {X : Type} (fresh dead : X)
    (old : Fin m → X) (i : Fin m) :
    twoCases fresh dead old (shiftState i) = old i := rfl

def preloadOne (c : Source.Controller) (b : Bool) : Source.Controller where
  size := c.size + 2
  machine := {
    start := zeroState
    final := twoCases false false c.machine.final
    put := fun i a =>
      twoCases (if a = b then shiftState c.machine.start else deadState)
        deadState (fun j => shiftState (c.machine.put j a)) i
    get := fun i a =>
      twoCases deadState deadState (fun j => shiftState (c.machine.get j a)) i
  }

def preload : Source.Controller → Source.Bits → Source.Controller
  | c, [] => c
  | c, b :: w => preloadOne (preload c w) b

@[simp]
theorem preloadOne_final_shift (c : Source.Controller) (b : Bool)
    (i : Fin c.size) :
    (preloadOne c b).machine.final (shiftState i) = c.machine.final i := by
  rfl

@[simp]
theorem preloadOne_put_shift (c : Source.Controller) (b a : Bool)
    (i : Fin c.size) :
    (preloadOne c b).machine.put (shiftState i) a =
      shiftState (c.machine.put i a) := by
  rfl

@[simp]
theorem preloadOne_get_shift (c : Source.Controller) (b a : Bool)
    (i : Fin c.size) :
    (preloadOne c b).machine.get (shiftState i) a =
      shiftState (c.machine.get i a) := by
  rfl

@[simp]
theorem preloadOne_put_zero (c : Source.Controller) (b : Bool) :
    (preloadOne c b).machine.put zeroState b = shiftState c.machine.start := by
  simp [preloadOne, twoCases, zeroState, shiftState]

@[simp]
theorem preloadOne_put_zero_ne (c : Source.Controller) (b a : Bool)
    (h : a ≠ b) :
    (preloadOne c b).machine.put zeroState a = deadState := by
  simp [preloadOne, h]

@[simp]
theorem preloadOne_get_zero (c : Source.Controller) (b a : Bool) :
    (preloadOne c b).machine.get zeroState a = deadState := by
  rfl

@[simp]
theorem preloadOne_put_dead (c : Source.Controller) (b a : Bool) :
    (preloadOne c b).machine.put deadState a = deadState := by
  rfl

@[simp]
theorem preloadOne_get_dead (c : Source.Controller) (b a : Bool) :
    (preloadOne c b).machine.get deadState a = deadState := by
  rfl

@[simp]
theorem preloadOne_final_zero (c : Source.Controller) (b : Bool) :
    (preloadOne c b).machine.final zeroState = false := by
  rfl

@[simp]
theorem preloadOne_final_dead (c : Source.Controller) (b : Bool) :
    (preloadOne c b).machine.final deadState = false := by
  rfl

theorem shift_runs (c : Source.Controller) (b : Bool)
    (i : Fin c.size) (q : Source.Bits) :
    Queue.Runs (preloadOne c b).machine (shiftState i) q ↔
      Queue.Runs c.machine i q := by
  constructor
  · intro h
    exact Queue.Runs.rec (M := (preloadOne c b).machine)
      (motive := fun s q _ => ∀ i, s = shiftState i →
        Queue.Runs c.machine i q)
      (stop := by
        intro s hfinal j hs
        subst s
        exact .stop (by simpa [preloadOne] using hfinal))
      (put := by
        intro s q a hstep ih j hs
        subst s
        apply Queue.Runs.put a
        apply ih (c.machine.put j a)
        simp [preloadOne])
      (get := by
        intro s q a hstep ih j hs
        subst s
        apply Queue.Runs.get
        apply ih (c.machine.get j a)
        simp [preloadOne])
      h i rfl
  · intro h
    exact Queue.Runs.rec (M := c.machine)
      (motive := fun s q _ =>
        Queue.Runs (preloadOne c b).machine (shiftState s) q)
      (stop := by
        intro s hfinal
        exact .stop (by simpa [preloadOne] using hfinal))
      (put := by
        intro s q a hstep ih
        apply Queue.Runs.put a
        exact ih)
      (get := by
        intro s q a hstep ih
        exact Queue.Runs.get ih)
      h

theorem dead_no_runs (c : Source.Controller) (b : Bool)
    (q : Source.Bits) :
    ¬ Queue.Runs (preloadOne c b).machine deadState q := by
  intro h
  exact Queue.Runs.rec (M := (preloadOne c b).machine)
    (motive := fun s q _ => s = deadState → False)
    (stop := by
      intro s hfinal hs
      subst s
      simp [preloadOne] at hfinal)
    (put := by
      intro s q a hstep ih hs
      subst s
      apply ih
      simp [preloadOne])
    (get := by
      intro s q a hstep ih hs
      subst s
      apply ih
      simp [preloadOne])
    h rfl

theorem fresh_runs (c : Source.Controller) (b : Bool) (q : Source.Bits) :
    Queue.Runs (preloadOne c b).machine (preloadOne c b).machine.start q ↔
      Queue.Runs c.machine c.machine.start (q ++ [b]) := by
  constructor
  · intro h
    exact Queue.Runs.rec (M := (preloadOne c b).machine)
      (motive := fun s q _ => s = zeroState →
        Queue.Runs c.machine c.machine.start (q ++ [b]))
      (stop := by
        intro s hfinal hs
        subst s
        simp [preloadOne] at hfinal)
      (put := by
        intro s q a hstep ih hs
        subst s
        by_cases hab : a = b
        · subst a
          have hstep' : Queue.Runs (preloadOne c b).machine
              (shiftState c.machine.start) (q ++ [b]) := by
            simpa only [preloadOne_put_zero] using hstep
          simpa [List.append_assoc] using
            (shift_runs c b c.machine.start (q ++ [b])).mp hstep'
        · have hd : Queue.Runs (preloadOne c b).machine deadState (q ++ [a]) := by
            simpa only [preloadOne_put_zero_ne c b a hab] using hstep
          exact False.elim (dead_no_runs c b (q ++ [a]) hd))
      (get := by
        intro s q a hstep ih hs
        subst s
        have hd : Queue.Runs (preloadOne c b).machine deadState q := by
          simpa only [preloadOne_get_zero] using hstep
        exact False.elim (dead_no_runs c b _ hd))
      h rfl
  · intro h
    apply Queue.Runs.put b
    simpa [preloadOne] using
      (shift_runs c b c.machine.start (q ++ [b])).mpr h

theorem preload_runs (c : Source.Controller) (w q : Source.Bits) :
    Queue.Runs (preload c w).machine (preload c w).machine.start q ↔
      Queue.Runs c.machine c.machine.start (q ++ w) := by
  induction w generalizing q with
  | nil => simp [preload]
  | cons b w ih =>
    rw [preload]
    rw [fresh_runs]
    simpa [List.append_assoc] using (ih (q := q ++ [b]))

theorem preload_iff (c : Source.Controller) (w : Source.Bits) :
    Queue.acceptsQueue (preload c w).machine ↔
      Queue.Runs c.machine c.machine.start w := by
  change Queue.Runs (preload c w).machine (preload c w).machine.start [] ↔ _
  simpa using (preload_runs c w [])

def entry (c : Source.Controller) (i : Fin c.size) : Tree :=
  node (truth (c.machine.final i))
    (node (num (c.machine.put i false).val)
      (node (num (c.machine.put i true).val)
        (node (num (c.machine.get i false).val)
          (num (c.machine.get i true).val))))

def controllerCode (c : Source.Controller) : Tree :=
  node (num c.size)
    (node (num c.machine.start.val)
      (cells (entry c) (List.finRange c.size)))

theorem build_preloadOne {I : Type} (s : I → Tree)
    (c : I → Source.Controller) (b : I → Bool)
    (hc : Builds s (fun i => controllerCode (c i)))
    (hb : Bit s b) :
    Builds s (fun i => controllerCode (preloadOne (c i) (b i))) := by
  have hsize : Num s (fun i => (c i).size) := hc.left
  have hstart : Num s (fun i => (c i).machine.start.val) := hc.right.left
  have hentries : Series s (fun i j => entry (c i) j)
      (fun i => List.finRange (c i).size) := hc.right.right
  have hsize2 : Num s (fun i => (c i).size + 2) := by
    simpa [Nat.add_assoc] using hsize.succ.succ
  have shift_val : ∀ {m : Nat} (i : Fin m), (shiftState i).val = i.val + 2 := by
    intro m i
    simp [shiftState]
  let U : (Σ i, Fin (c i).size) → Tree := fun j =>
    node (s j.1) (entry (c j.1) j.2)
  have hshiftEntry : Builds U (fun j =>
      entry (preloadOne (c j.1) (b j.1)) (shiftState j.2)) := by
    let src := Builds.input U
    have hf : Bit U (fun j => (c j.1).machine.final j.2) := src.right.left
    have hpf : Num U (fun j => (c j.1).machine.put j.2 false |>.val) :=
      src.right.right.left
    have hpt : Num U (fun j => (c j.1).machine.put j.2 true |>.val) :=
      src.right.right.right.left
    have hgf : Num U (fun j => (c j.1).machine.get j.2 false |>.val) :=
      src.right.right.right.right.left
    have hgt : Num U (fun j => (c j.1).machine.get j.2 true |>.val) :=
      src.right.right.right.right.right
    refine (hf.node (hpf.succ.succ.node
      (hpt.succ.succ.node (hgf.succ.succ.node hgt.succ.succ)))).congr ?_
    intro j
    simp [entry, shift_val, Nat.add_assoc]
  have hold : Series s
      (fun i j => entry (preloadOne (c i) (b i)) j)
      (fun i => (List.finRange (c i).size).map shiftState) := by
    apply Series.map hentries
    change Builds U _
    exact hshiftEntry
  have hstart2 : Num s (fun i => (c i).machine.start.val + 2) := by
    simpa [Nat.add_assoc] using hstart.succ.succ
  have hdead : Num s (fun _ : I => 1) := Num.fixed s 1
  have hfalse : Bit s (fun _ : I => false) := Bit.fixed s false
  have hputF : Num s (fun i => if b i then 1 else (c i).machine.start.val + 2) :=
    (hb.cond hdead hstart2).congr (fun i => by
      by_cases e : b i <;> simp [e])
  have hputT : Num s (fun i => if b i then (c i).machine.start.val + 2 else 1) :=
    (hb.cond hstart2 hdead).congr (fun i => by
      by_cases e : b i <;> simp [e])
  have hfresh : Builds s (fun i => entry (preloadOne (c i) (b i)) zeroState) := by
    refine (hfalse.node (hputF.node (hputT.node (hdead.node hdead)))).congr ?_
    intro i
    cases e : b i <;> simp [entry, preloadOne, zeroState, deadState, twoCases, e,
      shiftState, Nat.add_assoc]
  have hdeadEntry : Builds s (fun i => entry (preloadOne (c i) (b i)) deadState) := by
    refine (hfalse.node (hdead.node (hdead.node (hdead.node hdead)))).congr ?_
    intro i
    simp [entry, preloadOne]
    simp [deadState]
  have hall : Series s
      (fun i j => entry (preloadOne (c i) (b i)) j)
      (fun i => List.finRange (preloadOne (c i) (b i)).size) := by
    refine (Series.cons hfresh (Series.cons hdeadEntry hold)).congr ?_
    intro i
    apply congrArg (cells (fun j => entry (preloadOne (c i) (b i)) j))
    change (zeroState :: deadState :: (List.finRange (c i).size).map shiftState) =
      List.finRange ((c i).size + 2)
    simp [List.finRange_succ, zeroState, deadState, shiftState]
  exact hsize2.node ((Num.fixed s 0).node hall)

theorem build_preload {I : Type} (s : I → Tree) (c : I → Source.Controller)
    (w : I → Source.Bits)
    (hc : Builds s (fun i => controllerCode (c i)))
    (hw : Builds s (fun i => cells truth (w i))) :
    Builds s (fun i => controllerCode (preload (c i) (w i))) := by
  have hstep : Builds (foldInput s (fun _ b => truth b) (fun _ d => controllerCode d))
      (fun j => controllerCode (preloadOne j.2.1 j.2.2)) := by
    apply build_preloadOne
    · exact (Builds.input _).right.left
    · exact (Builds.input _).right.right
  have h := Series.foldr (E := fun _ b => truth b) (F := fun _ d => controllerCode d)
      hw c
      (fun _ b a => preloadOne a b) hc hstep
  have fold_preload : ∀ (d : Source.Controller) (v : Source.Bits),
      v.foldr (fun b a => preloadOne a b) d = preload d v := by
    intro d v
    induction v with
    | nil => rfl
    | cons b v ih =>
      simp [preload, ih]
  exact h.congr (fun i => by simp [fold_preload])

end Matching.Adversary.Run
