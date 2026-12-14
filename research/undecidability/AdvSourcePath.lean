import AdvSourceRun

/-! Concatenation, finite choice and iteration of log fragments. -/
namespace Matching.Adversary.Source

open Queue (Machine Runs acceptsQueue)
variable {m n : Nat} {X Y : Type}

inductive Path (r : X → X → Prop) : X → X → Prop where
  | stop {x} : Path r x x
  | next {x y z} : r x y → Path r y z → Path r x z

variable {p : Rx} {q u v : Bits}

theorem star_iff : Using (.star p) q v ↔ Path (Using p) q v := by
  constructor
  · rintro ⟨w,h,k⟩
    change Many (matchesLog p) w at h
    induction h generalizing q with
    | nil =>
      cases Option.some.inj k
      exact .stop
    | cons a _ ih =>
      obtain ⟨t,b,c⟩ := (replay_split _ _ _ _).mp k
      exact .next ⟨_,a,b⟩ (ih c)
  · intro h
    induction h with
    | stop => exact ⟨[],Many.nil,rfl⟩
    | next k _ ih =>
      obtain ⟨x,a,b⟩ := k
      obtain ⟨y,c,d⟩ := ih
      exact ⟨x++y,Many.cons a c,(replay_split _ _ _ _).mpr ⟨_,b,d⟩⟩

def choose (f : X → Rx) : List X → Rx
  | [] => .fail
  | x :: l => .plus (f x) (choose f l)

theorem choose_iff {f : X → Rx} {l} : Using (choose f l) q v ↔ ∃ x ∈ l, Using (f x) q v := by
  induction l with
  | nil =>
    exact ⟨fun ⟨_,k,_⟩ => False.elim k,fun ⟨_,k,_⟩ => nomatch k⟩
  | cons x l ih =>
    rw [choose,plus_iff,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]

def spell : Log → Rx
  | [] => .unit
  | a :: w => .seq (.letter a) (spell w)

theorem spell_match (x y : Log) : matchesLog (spell x) y ↔ y = x := by
  induction x generalizing y with
  | nil => exact Iff.rfl
  | cons a x h =>
    simp only [spell,matchesLog,h]
    constructor
    · rintro ⟨_,_,rfl,rfl,rfl⟩
      rfl
    · rintro rfl
      exact ⟨[a],x,rfl,rfl,rfl⟩

theorem spell_iff {w} : Using (spell w) q v ↔ replay w q = some v := by
  simp [Using,spell_match]

def putBits (x : Bits) := spell (x.map Action.put)
def getBits (x : Bits) := spell (x.map Action.get)

theorem put_bits {x} : Using (putBits x) q v ↔ q ++ x = v := by
  rw [putBits,spell_iff]
  induction x generalizing q with
  | nil => simp [replay]
  | cons b x h =>
    rw [List.map_cons,replay,h,List.append_assoc]
    rfl

theorem get_bits {x} : Using (getBits x) q v ↔ q = x ++ v := by
  rw [getBits,spell_iff]
  induction x generalizing q with
  | nil => simp [replay]
  | cons b x h =>
    cases q with
    | nil => simp [replay]
    | cons c q =>
      by_cases a : b = c
      · subst c
        simp [replay,h]
      · simp [replay,a,Ne.symm a]

end Matching.Adversary.Source
