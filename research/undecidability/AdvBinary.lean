import AdvDecode
import AdvDiagonalInput

/-! Conventional prefix notation for the public decision problem.
A leaf is 0. A binary node is 1 followed by its two subtrees.
The compiler's escaped queue representation remains internal. -/
namespace Matching.Adversary.Run

open Source
open Arena.Code (PureInput PureSolvable instanceOf)
variable {I : Type} {s : I → Tree} {c : I → Controller} {p : Prog}

def prefixBits : Tree → Source.Bits
  | .nil => [false]
  | .node u v => true :: (prefixBits u ++ prefixBits v)

def parseTree : Nat → Source.Bits → Option (Tree × Source.Bits)
  | 0, _ => none
  | _+1, [] => none
  | _+1, false :: w => some (.nil,w)
  | n+1, true :: w => do
      let (l,v) ← parseTree n w
      let (r,u) ← parseTree n v
      return (.node l r,u)

theorem parse_prefix (x : Tree) (w : Source.Bits) (n : Nat)
    (h : (prefixBits x).length ≤ n) :
    parseTree n (prefixBits x ++ w) = some (x,w) := by
  induction x generalizing w n with
  | nil =>
    cases n with
    | zero => simp [prefixBits] at h
    | succ => rfl
  | node x y l r =>
    cases n with
    | zero => simp [prefixBits] at h
    | succ n =>
      simp only [prefixBits,List.length_cons,List.length_append] at h
      simp [prefixBits,List.append_assoc,parseTree,l _ n (by omega),r _ n (by omega)]

def output (P : Problem) : Source.Bits := prefixBits (Print.encode P)

def readProblem (w : Source.Bits) : Option Problem := do
  let (x,[]) ← parseTree w.length w | none
  Print.canonicalRead x

theorem read_output (P : Problem) : readProblem (output P) = some P := by
  have v := parse_prefix (Print.encode P) [] _ (Nat.le_refl _)
  rw [List.append_nil] at v
  simp [readProblem,output,v,Print.canonicalRead_encode]

theorem parse_sound {n : Nat} {w z : Source.Bits} {x : Tree}
    (h : parseTree n w = some (x,z)) : w = prefixBits x ++ z := by
  induction n generalizing w z x with
  | zero => simp [parseTree] at h
  | succ n ih =>
    rcases w with _|⟨b,w⟩
    · simp [parseTree] at h
    cases b
    · simp only [parseTree,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    · rw [parseTree] at h
      cases p : parseTree n w with
      | none => simp [p] at h
      | some q =>
        obtain ⟨l,v⟩ := q
        cases u : parseTree n v with
        | none => simp [p,u] at h
        | some q =>
          obtain ⟨r,s⟩ := q
          simp [p,u] at h
          obtain ⟨rfl,rfl⟩ := h
          simp [prefixBits,ih p,ih u]

theorem read_iff {P : Problem} {w : Source.Bits} :
    readProblem w = some P ↔ output P = w := by
  constructor
  · intro h
    unfold readProblem at h
    cases v : parseTree w.length w with
    | none => simp [v] at h
    | some z =>
      rcases z with ⟨x,_|⟨b,l⟩⟩
      · have k : Print.canonicalRead x = some P := by simpa [v] using h
        cases e : Print.read x with
        | none => simp [Print.canonicalRead,e] at k
        | some q =>
          by_cases a : Print.encode q = x
          · simp [Print.canonicalRead,e,a] at k
            subst q
            exact (congrArg prefixBits a).trans (by simpa using (parse_sound v).symm)
          · simp [Print.canonicalRead,e,a] at k
      · simp [v] at h
  · rintro rfl
    exact read_output _

theorem output_injective : Function.Injective output :=
  fun {_ _} h => Option.some.inj ((read_output _).symm.trans
    ((congrArg readProblem h).trans (read_output _)))

theorem prefixProgram : Words id prefixBits := by
  apply Builds.treeRec (fun x => cells truth (prefixBits x))
  let f := fun j : Tree × Tree =>
    Tree.node (cells truth (prefixBits j.1)) (cells truth (prefixBits j.2))
  have l : Words f (fun j => prefixBits j.1) := (Builds.input f).left
  have r : Words f (fun j => prefixBits j.2) := (Builds.input f).right
  exact (Bit.fixed f true).node (l.append r)

theorem outputProgram {q : I → Problem} (h : Builds s (fun i => Print.encode (q i))) :
    Words s (fun i => output (q i)) :=
  prefixProgram.along (fun i => Print.encode (q i)) h

end Matching.Adversary.Run
