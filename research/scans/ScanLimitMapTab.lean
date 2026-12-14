import ScanLimitTable

namespace Matching.Scan.Limit

open HOM.Computability

variable {A B : Type}

def Tab.set (a : Tab A) (x : A) (f : A → B) (y : B) (z : A) :=
  if a.enc z = a.enc x then y else f z

def Tab.extend (a : Tab A) (b : Tab B) (x : A) (fs : List (A → B)) :=
  fs.flatMap fun f => b.rows.map (a.set x f)

/-- Start with all constants and update one argument at a time. -/
def Tab.fill (a : Tab A) (b : Tab B) (xs : List A) : List (A → B) :=
  xs.foldr (a.extend b) (b.rows.map (fun y _ => y))

theorem Tab.hit (a : Tab A) (b : Tab B) (xs : List A) (f : A → B) :
    ∃ g ∈ a.fill b xs, ∀ z ∈ xs, g z = f z := by
  induction xs with
  | nil =>
    exact ⟨fun _ => b.default,List.mem_map.mpr ⟨_,b.full b.default,rfl⟩,
      fun _ h => nomatch h⟩
  | cons x xs ih =>
    obtain ⟨g,h,v⟩ := ih
    refine ⟨a.set x g (f x),List.mem_flatMap.mpr
      ⟨g,h,List.mem_map.mpr ⟨_,b.full (f x),rfl⟩⟩,?_⟩
    intro z m
    unfold set
    split
    · next e => exact congrArg f (a.inj e).symm
    · next e => exact v z ((List.mem_cons.mp m).resolve_left (fun w => e (congrArg a.enc w)))

theorem Tab.complete (a : Tab A) (b : Tab B) (f : A → B) : f ∈ a.fill b a.rows := by
  obtain ⟨g,h,v⟩ := a.hit b a.rows f
  have e : g = f := funext (fun x => v x (a.full x))
  exact e ▸ h

def Tab.fn (a : Tab A) (b : Tab B) : Tab (A → B) where
  enc f := graph a (fun x => b.enc (f x))
  inj := by
    intro f g h
    funext x
    have e := congrArg (fun m => get m (a.enc x)) h
    rw [read_graph,read_graph] at e
    exact b.inj e
  rows := a.fill b a.rows
  full := a.complete b
  default := fun _ => b.default

end Matching.Scan.Limit
