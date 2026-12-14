import AdvRegular

/-! # Running several queues on a single queue -/

/-! A single queue can carry several FIFO queues.  A segment is a framed
    queue: each bit is stored as `true,b`, followed by a `false` separator.
    The regular controller rotates the front segment to the back while
    copying its contents. -/
namespace Matching.Adversary.Run

open Source
open Queue

abbrev Bits := Source.Bits

def frameTape (a tail : Bits) : Bits := frame a ++ tail

def replacePair (b : Bool) : Rx :=
  .seq (getBits [true,b]) (putBits [true,b])

def copyOnePair : Rx := Source.choose replacePair [false,true]

def copyingPair : Rx := .star copyOnePair

def rotateOne : Rx :=
  .seq copyingPair (.seq (getBits [false]) (putBits [false]))

def putOne (b : Bool) : Rx :=
  .seq copyingPair
    (.seq (getBits [false])
      (.seq (putBits [true,b]) (putBits [false])))

def getOne (b : Bool) : Rx :=
  .seq (getBits [true,b])
    (.seq copyingPair
      (.seq (getBits [false]) (putBits [false])))

def emptyOne : Rx := .seq (getBits [false]) (putBits [false])

theorem escape_append (x y : Bits) :
    escape (x ++ y) = escape x ++ escape y := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [escape, ih]

theorem frame_nil : frame [] = [false] := by rfl

theorem frame_cons (b : Bool) (x : Bits) :
    frame (b :: x) = [true,b] ++ frame x := by
  rfl

theorem frame_append (x y : Bits) :
    frame (x ++ y) = escape x ++ frame y := by
  simp only [frame, escape_append, List.append_assoc]

theorem frameTape_append (x a tail : Bits) :
    frameTape (x ++ a) tail = escape x ++ frameTape a tail := by
  simp [frameTape, frame_append, List.append_assoc]

theorem frameTape_nil (tail : Bits) : frameTape [] tail = false :: tail := by
  rfl

theorem frameTape_cons (b : Bool) (x tail : Bits) :
    frameTape (b :: x) tail = [true,b] ++ frameTape x tail := by
  simp [frameTape, frame_cons]

theorem frame_prefix_pair {a tail v : Bits} {b : Bool} :
    frameTape a tail = [true,b] ++ v ↔
      ∃ x, a = b :: x ∧ v = frameTape x tail := by
  cases a with
  | nil => simp [frameTape_nil]
  | cons c x =>
    constructor
    · intro h
      rw [frameTape_cons] at h
      have h' := (List.cons.inj (List.cons.inj h).2)
      rcases h' with ⟨rfl,rfl⟩
      exact ⟨x,rfl,rfl⟩
    · rintro ⟨y,ha,hv⟩
      rw [ha,hv,frameTape_cons]

theorem frame_separator {a tail v : Bits} :
    frameTape a tail = false :: v ↔ a = [] ∧ v = tail := by
  cases a with
  | nil => simp [frameTape_nil, eq_comm]
  | cons b x => simp [frameTape_cons]

theorem replacePair_iff {a tail q : Bits} (b : Bool) :
    Using (replacePair b) (frameTape a tail) q ↔
      ∃ x, a = b :: x ∧ q = frameTape x tail ++ [true,b] := by
  rw [replacePair, seq_iff]
  constructor
  · rintro ⟨u,hget,hput⟩
    obtain ⟨x,ha,hu⟩ := (frame_prefix_pair.mp (get_bits.mp hget))
    refine ⟨x,ha,?_⟩
    have hp := put_bits.mp hput
    rw [hu] at hp
    exact hp.symm
  · rintro ⟨x,ha,hq⟩
    subst a
    refine ⟨frameTape x tail, get_bits.mpr ?_, put_bits.mpr ?_⟩
    · exact frame_prefix_pair.mpr ⟨x,rfl,rfl⟩
    · exact hq.symm

theorem copyOnePair_iff {a tail q : Bits} :
    Using copyOnePair (frameTape a tail) q ↔
      ∃ b x, a = b :: x ∧ q = frameTape x tail ++ [true,b] := by
  rw [copyOnePair, choose_iff]
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨x,ha,hq⟩ := (replacePair_iff b).mp h
    exact ⟨b,x,ha,hq⟩
  · rintro ⟨b,x,ha,hq⟩
    exact ⟨b,by simp, (replacePair_iff b).mpr ⟨x,ha,hq⟩⟩

theorem copy_forward_pair (h : Path (Using copyOnePair) u q) :
    ∀ a tail, u = frameTape a tail →
      ∃ x v, a = x ++ v ∧ q = frameTape v tail ++ escape x := by
  induction h with
  | stop =>
    intro a tail e
    exact ⟨[],a,rfl,by rw [e]; simp [escape]⟩
  | next h _ ih =>
    rintro a tail rfl
    obtain ⟨b,x,rfl,rfl⟩ := copyOnePair_iff.mp h
    obtain ⟨y,v,rfl,e⟩ := ih x (tail ++ [true,b])
      (by simp [frameTape, List.append_assoc])
    refine ⟨b :: y,v,rfl,?_⟩
    simp [frameTape, escape, e, List.append_assoc]

theorem copy_backward_pair {a tail x v : Bits} (h : a = x ++ v) :
    Path (Using copyOnePair) (frameTape a tail)
      (frameTape v tail ++ escape x) := by
  subst a
  induction x generalizing tail with
  | nil => simpa [escape] using
      (Path.stop : Path (Using copyOnePair) (frameTape v tail) (frameTape v tail))
  | cons b x ih =>
    have hc : Using copyOnePair
        (frameTape ((b :: x) ++ v) tail)
        (frameTape (x ++ v) tail ++ [true,b]) :=
      copyOnePair_iff.mpr ⟨b,x ++ v,by simp,rfl⟩
    refine .next hc ?_
    simpa [frameTape, escape, List.append_assoc] using
      (ih (tail := tail ++ [true,b]))

theorem copyingPair_iff {a tail q : Bits} :
    Using copyingPair (frameTape a tail) q ↔
      ∃ x v, a = x ++ v ∧ q = frameTape v tail ++ escape x := by
  rw [copyingPair, star_iff]
  constructor
  · exact fun h => copy_forward_pair h _ _ rfl
  · rintro ⟨x,v,rfl,rfl⟩
    exact copy_backward_pair rfl

theorem rotateOne_iff {a tail q : Bits} :
    Using rotateOne (frameTape a tail) q ↔ q = tail ++ frame a := by
  rw [rotateOne, seq_iff]
  constructor
  · rintro ⟨u,hcopy,hrest⟩
    obtain ⟨x,v,ha,hu⟩ := copyingPair_iff.mp hcopy
    obtain ⟨w,hsep,hput⟩ := seq_iff.mp hrest
    have hfr : frameTape v (tail ++ escape x) = false :: w := by
      calc
        frameTape v (tail ++ escape x) = frameTape v tail ++ escape x := by
          simp [frameTape, List.append_assoc]
        _ = u := hu.symm
        _ = false :: w := get_bits.mp hsep
    obtain ⟨hv,htail⟩ := frame_separator.mp hfr
    have hq := put_bits.mp hput
    subst v
    have ha' : a = x := by simpa using ha
    subst a
    rw [htail] at hq
    have hq' : tail ++ frame x = q := by
      change tail ++ (escape x ++ [false]) = q
      simpa only [List.append_assoc] using hq
    simpa only [List.append_nil] using hq'.symm
  · intro h
    subst q
    refine ⟨frameTape [] (tail ++ escape a), ?_, ?_⟩
    · apply copyingPair_iff.mpr
      refine ⟨a,[],by simp,?_⟩
      simp [frameTape, List.append_assoc]
    · refine seq_iff.mpr ⟨tail ++ escape a, ?_, ?_⟩
      · exact get_bits.mpr (by simp [frameTape_nil])
      · exact put_bits.mpr (by simp [frame, List.append_assoc])

theorem putOne_iff {a tail q : Bits} (b : Bool) :
    Using (putOne b) (frameTape a tail) q ↔
      q = tail ++ frame (a ++ [b]) := by
  rw [putOne, seq_iff]
  constructor
  · rintro ⟨u,hcopy,hrest⟩
    obtain ⟨x,v,ha,hu⟩ := copyingPair_iff.mp hcopy
    obtain ⟨w,hsep,hrest'⟩ := seq_iff.mp hrest
    obtain ⟨z,hpair,hfalse⟩ := seq_iff.mp hrest'
    have hfr : frameTape v (tail ++ escape x) = false :: w := by
      calc
        frameTape v (tail ++ escape x) = frameTape v tail ++ escape x := by
          simp [frameTape, List.append_assoc]
        _ = u := hu.symm
        _ = false :: w := get_bits.mp hsep
    obtain ⟨hv,htail⟩ := frame_separator.mp hfr
    have hp := put_bits.mp hpair
    have hf := put_bits.mp hfalse
    subst v
    have ha' : a = x := by simpa using ha
    subst a
    rw [htail] at hp
    rw [← hp] at hf
    have hq' : tail ++ frame (x ++ [b]) = q := by
      rw [frame_append]
      simpa [frame, escape, List.append_assoc] using hf
    simpa only [List.append_nil, List.nil_append] using hq'.symm
  · intro h
    subst q
    refine ⟨frameTape [] (tail ++ escape a), ?_, ?_⟩
    · apply copyingPair_iff.mpr
      refine ⟨a,[],by simp,?_⟩
      simp [frameTape, List.append_assoc]
    · refine seq_iff.mpr ⟨tail ++ escape a, ?_, ?_⟩
      · exact get_bits.mpr (by simp [frameTape_nil])
      · refine seq_iff.mpr ⟨tail ++ escape a ++ [true,b], ?_, ?_⟩
        · exact put_bits.mpr rfl
        · exact put_bits.mpr (by simp [frame, escape_append, escape, List.append_assoc])

theorem getOne_iff {a tail q : Bits} (b : Bool) :
    Using (getOne b) (frameTape a tail) q ↔
      ∃ x, a = b :: x ∧ q = tail ++ frame x := by
  rw [getOne, seq_iff]
  constructor
  · rintro ⟨u,hget,hrot⟩
    obtain ⟨x,ha,hu⟩ := frame_prefix_pair.mp (get_bits.mp hget)
    rw [hu] at hrot
    have hq := (rotateOne_iff (a := x) (tail := tail) (q := q)).mp
      (show Using rotateOne (frameTape x tail) q by simpa [rotateOne] using hrot)
    exact ⟨x,ha,hq⟩
  · rintro ⟨x,ha,hq⟩
    subst a
    refine ⟨frameTape x tail, ?_, ?_⟩
    · exact get_bits.mpr (frame_prefix_pair.mpr ⟨x,rfl,rfl⟩)
    · exact rotateOne_iff.mpr hq

theorem emptyOne_iff {tail q : Bits} :
    Using emptyOne (frameTape [] tail) q ↔ q = tail ++ frame [] := by
  rw [emptyOne, seq_iff]
  constructor
  · rintro ⟨u,hget,hput⟩
    have hu : frameTape [] tail = false :: u := get_bits.mp hget
    have htail : u = tail := (frame_separator.mp hu).2
    have hq := put_bits.mp hput
    rw [htail] at hq
    simpa [frame, escape] using hq.symm
  · intro h
    subst q
    refine ⟨tail, get_bits.mpr (by simp [frameTape_nil]), ?_⟩
    exact put_bits.mpr (by simp [frame, escape])

theorem emptyOne_general {a tail q : Bits} :
    Using emptyOne (frameTape a tail) q ↔
      a = [] ∧ q = tail ++ frame [] := by
  rw [emptyOne, seq_iff]
  constructor
  · rintro ⟨u,hget,hput⟩
    have hfr : frameTape a tail = false :: u := get_bits.mp hget
    obtain ⟨ha,hu⟩ := frame_separator.mp hfr
    have hq := put_bits.mp hput
    rw [hu] at hq
    exact ⟨ha,by simpa [frame, escape] using hq.symm⟩
  · rintro ⟨rfl,hq⟩
    subst q
    refine ⟨tail,get_bits.mpr (by simp [frameTape_nil]),?_⟩
    apply put_bits.mpr
    change tail ++ [false] = tail ++ (escape [] ++ [false])
    rfl

def concatFrames : List Bits → Bits
  | [] => []
  | a :: xs => frame a ++ concatFrames xs

def rotateList : List Bits → List Bits
  | [] => []
  | a :: xs => xs ++ [a]

def rotateN : Nat → List Bits → List Bits
  | 0, xs => xs
  | n+1, xs => rotateN n (rotateList xs)

def repeatRx (r : Rx) : Nat → Rx
  | 0 => .unit
  | n+1 => .seq r (repeatRx r n)

theorem concatFrames_append (xs ys : List Bits) :
    concatFrames (xs ++ ys) = concatFrames xs ++ concatFrames ys := by
  induction xs with
  | nil => simp [concatFrames]
  | cons a xs ih => simp [concatFrames, ih, List.append_assoc]

theorem concatFrames_cons (a : Bits) (xs : List Bits) :
    concatFrames (a :: xs) = frameTape a (concatFrames xs) := by
  rfl

theorem rotateList_nonempty {xs : List Bits} (h : xs ≠ []) :
    rotateList xs ≠ [] := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons => simp [rotateList]

theorem concatFrames_rotate {a : Bits} {xs : List Bits} :
    concatFrames (rotateList (a :: xs)) = concatFrames xs ++ frame a := by
  rw [rotateList, concatFrames_append]
  simp [concatFrames]

theorem rotateN_append_length (pre ys : List Bits) :
    rotateN pre.length (pre ++ ys) = ys ++ pre := by
  induction pre generalizing ys with
  | nil => simp [rotateN]
  | cons a pre ih =>
    simp only [List.length_cons, rotateN, rotateList, List.cons_append]
    rw [List.append_assoc, ih (ys := ys ++ [a])]
    simp [List.append_assoc]

theorem repeat_rotate_iff {xs : List Bits} (hx : xs ≠ []) (n : Nat) {q : Bits} :
    Using (repeatRx rotateOne n) (concatFrames xs) q ↔
      q = concatFrames (rotateN n xs) := by
  induction n generalizing xs q with
  | zero => simp [repeatRx, Using, matchesLog, replay, rotateN, eq_comm]
  | succ n ih =>
    rw [repeatRx, seq_iff]
    constructor
    · rintro ⟨u,hrot,hrest⟩
      cases xs with
      | nil => cases hx rfl
      | cons a xs =>
        have hu : u = concatFrames (rotateList (a :: xs)) := by
          rw [concatFrames_cons] at hrot
          rw [rotateOne_iff] at hrot
          rw [← concatFrames_rotate] at hrot
          exact hrot
        rw [hu] at hrest
        have hne : rotateList (a :: xs) ≠ [] := rotateList_nonempty (by simp)
        have hq := (ih (xs := rotateList (a :: xs)) hne).mp hrest
        simpa [rotateN] using hq
    · intro h
      cases xs with
      | nil => cases hx rfl
      | cons a xs =>
        have hrot : Using rotateOne (concatFrames (a :: xs))
            (concatFrames (rotateList (a :: xs))) := by
          rw [concatFrames_cons, rotateOne_iff, concatFrames_rotate]
        have hne : rotateList (a :: xs) ≠ [] := rotateList_nonempty (by simp)
        have hrest : Using (repeatRx rotateOne n)
            (concatFrames (rotateList (a :: xs)))
            (concatFrames (rotateN n (rotateList (a :: xs)))) :=
          (ih (xs := rotateList (a :: xs)) hne).mpr rfl
        have hrest' : Using (repeatRx rotateOne n)
            (concatFrames (rotateList (a :: xs))) q := by
          simpa [h, rotateN] using hrest
        exact ⟨concatFrames (rotateList (a :: xs)),hrot,hrest'⟩

def atParts (i k : Nat) (r : Rx) : Rx :=
  .seq (repeatRx rotateOne i)
    (.seq r (repeatRx rotateOne k))

theorem rotate_prefix (pre : List Bits) (a : Bits) (suf : List Bits) :
    rotateN pre.length (pre ++ a :: suf) = (a :: suf) ++ pre := by
  simpa [List.cons_append] using rotateN_append_length pre (a :: suf)

theorem rotate_suffix (pre : List Bits) (a : Bits) (suf : List Bits) :
    rotateN suf.length (suf ++ pre ++ [a]) = (pre ++ [a]) ++ suf := by
  rw [List.append_assoc]
  simpa using rotateN_append_length suf (pre ++ [a])

theorem concatFrames_tail_frame (xs : List Bits) (a : Bits) :
    concatFrames xs ++ frame a = concatFrames (xs ++ [a]) := by
  rw [concatFrames_append]
  simp [concatFrames]

theorem atPut_iff {pre suf : List Bits} {a q : Bits} (b : Bool) :
    Using (atParts pre.length suf.length (putOne b))
      (concatFrames (pre ++ a :: suf)) q ↔
      q = concatFrames (pre ++ (a ++ [b]) :: suf) := by
  rw [atParts, seq_iff]
  constructor
  · rintro ⟨u,hpre,hrest⟩
    obtain ⟨v,hput,hpost⟩ := seq_iff.mp hrest
    have hx : pre ++ a :: suf ≠ [] := by simp
    have hu0 := (repeat_rotate_iff hx pre.length).mp hpre
    rw [rotate_prefix] at hu0
    have hu : u = frameTape a (concatFrames (suf ++ pre)) := by
      change u = frame a ++ concatFrames (suf ++ pre)
      exact hu0
    rw [hu] at hput
    have hv0 := (putOne_iff (a := a) (tail := concatFrames (suf ++ pre))
      (q := v) b).mp hput
    have hv : v = concatFrames ((suf ++ pre) ++ [a ++ [b]]) := by
      rw [concatFrames_tail_frame] at hv0
      exact hv0
    rw [hv] at hpost
    have hx2 : (suf ++ pre) ++ [a ++ [b]] ≠ [] := by simp
    have hpost0 := (repeat_rotate_iff hx2 suf.length).mp hpost
    rw [rotate_suffix] at hpost0
    simpa [List.cons_append, List.append_assoc] using hpost0
  · intro h
    subst q
    have hx : pre ++ a :: suf ≠ [] := by simp
    have hpre : Using (repeatRx rotateOne pre.length)
        (concatFrames (pre ++ a :: suf))
        (concatFrames (a :: suf ++ pre)) := by
      apply (repeat_rotate_iff hx pre.length).mpr
      rw [rotate_prefix]
    have hu : concatFrames (a :: suf ++ pre) =
        frameTape a (concatFrames (suf ++ pre)) := by
      change frame a ++ concatFrames (suf ++ pre) =
        frame a ++ concatFrames (suf ++ pre)
      rfl
    have hput : Using (putOne b)
        (concatFrames (a :: suf ++ pre))
        (concatFrames ((suf ++ pre) ++ [a ++ [b]])) := by
      rw [hu]
      apply (putOne_iff (a := a) (tail := concatFrames (suf ++ pre)) b).mpr
      rw [concatFrames_tail_frame]
    have hx2 : (suf ++ pre) ++ [a ++ [b]] ≠ [] := by simp
    have hpost : Using (repeatRx rotateOne suf.length)
        (concatFrames ((suf ++ pre) ++ [a ++ [b]]))
        (concatFrames (pre ++ (a ++ [b]) :: suf)) := by
      apply (repeat_rotate_iff hx2 suf.length).mpr
      rw [rotate_suffix]
      simp [List.cons_append]
    exact ⟨_,hpre,seq_iff.mpr ⟨_,hput,hpost⟩⟩

theorem atGet_iff {pre suf : List Bits} {a q : Bits} (b : Bool) :
    Using (atParts pre.length suf.length (getOne b))
      (concatFrames (pre ++ a :: suf)) q ↔
      ∃ x, a = b :: x ∧ q = concatFrames (pre ++ x :: suf) := by
  rw [atParts, seq_iff]
  constructor
  · rintro ⟨u,hpre,hrest⟩
    obtain ⟨v,hget,hpost⟩ := seq_iff.mp hrest
    have hx : pre ++ a :: suf ≠ [] := by simp
    have hu0 := (repeat_rotate_iff hx pre.length).mp hpre
    rw [rotate_prefix] at hu0
    have hu : u = frameTape a (concatFrames (suf ++ pre)) := by
      change u = frame a ++ concatFrames (suf ++ pre)
      exact hu0
    rw [hu] at hget
    obtain ⟨x,ha,hv0⟩ :=
      (getOne_iff (a := a) (tail := concatFrames (suf ++ pre))
        (q := v) b).mp hget
    have hv : v = concatFrames ((suf ++ pre) ++ [x]) := by
      rw [concatFrames_tail_frame] at hv0
      exact hv0
    rw [hv] at hpost
    have hx2 : (suf ++ pre) ++ [x] ≠ [] := by simp
    have hpost0 := (repeat_rotate_iff hx2 suf.length).mp hpost
    rw [rotate_suffix] at hpost0
    refine ⟨x,ha,?_⟩
    simpa [List.cons_append, List.append_assoc] using hpost0
  · rintro ⟨x,ha,hq⟩
    subst a
    subst q
    have hx : pre ++ (b :: x) :: suf ≠ [] := by simp
    have hpre : Using (repeatRx rotateOne pre.length)
        (concatFrames (pre ++ (b :: x) :: suf))
        (concatFrames ((b :: x) :: suf ++ pre)) := by
      apply (repeat_rotate_iff hx pre.length).mpr
      rw [rotate_prefix]
    have hu : concatFrames ((b :: x) :: suf ++ pre) =
        frameTape (b :: x) (concatFrames (suf ++ pre)) := by
      change frame (b :: x) ++ concatFrames (suf ++ pre) =
        frame (b :: x) ++ concatFrames (suf ++ pre)
      rfl
    have hget : Using (getOne b)
        (concatFrames ((b :: x) :: suf ++ pre))
        (concatFrames ((suf ++ pre) ++ [x])) := by
      rw [hu]
      apply (getOne_iff (a := b :: x) (tail := concatFrames (suf ++ pre)) b).mpr
      exact ⟨x,rfl,(concatFrames_tail_frame _ _).symm⟩
    have hx2 : (suf ++ pre) ++ [x] ≠ [] := by simp
    have hpost : Using (repeatRx rotateOne suf.length)
        (concatFrames ((suf ++ pre) ++ [x]))
        (concatFrames (pre ++ x :: suf)) := by
      apply (repeat_rotate_iff hx2 suf.length).mpr
      rw [rotate_suffix]
      simp [List.cons_append]
    exact ⟨_,hpre,seq_iff.mpr ⟨_,hget,hpost⟩⟩

theorem atEmpty_iff {pre suf : List Bits} {a q : Bits} :
    Using (atParts pre.length suf.length emptyOne)
      (concatFrames (pre ++ a :: suf)) q ↔
      a = [] ∧ q = concatFrames (pre ++ [] :: suf) := by
  rw [atParts, seq_iff]
  constructor
  · rintro ⟨u,hpre,hrest⟩
    obtain ⟨v,hempty,hpost⟩ := seq_iff.mp hrest
    have hx : pre ++ a :: suf ≠ [] := by simp
    have hu0 := (repeat_rotate_iff hx pre.length).mp hpre
    rw [rotate_prefix] at hu0
    have hu : u = frameTape a (concatFrames (suf ++ pre)) := by
      change u = frame a ++ concatFrames (suf ++ pre)
      exact hu0
    rw [hu] at hempty
    obtain ⟨ha,hv0⟩ :=
      (emptyOne_general (a := a) (tail := concatFrames (suf ++ pre))
        (q := v)).mp hempty
    have hv : v = concatFrames ((suf ++ pre) ++ [[]]) := by
      rw [concatFrames_tail_frame] at hv0
      exact hv0
    rw [hv] at hpost
    have hx2 : (suf ++ pre) ++ [[]] ≠ [] := by simp
    have hpost0 := (repeat_rotate_iff hx2 suf.length).mp hpost
    rw [rotate_suffix] at hpost0
    refine ⟨ha,?_⟩
    simpa [List.cons_append, List.append_assoc, concatFrames] using hpost0
  · rintro ⟨rfl,hq⟩
    subst q
    have hx : pre ++ [] :: suf ≠ [] := by simp
    have hpre : Using (repeatRx rotateOne pre.length)
        (concatFrames (pre ++ [] :: suf))
        (concatFrames ([] :: suf ++ pre)) := by
      apply (repeat_rotate_iff hx pre.length).mpr
      rw [rotate_prefix]
    have hu : concatFrames ([] :: suf ++ pre) =
        frameTape [] (concatFrames (suf ++ pre)) := by
      change frame [] ++ concatFrames (suf ++ pre) =
        frame [] ++ concatFrames (suf ++ pre)
      rfl
    have hempty : Using emptyOne
        (concatFrames ([] :: suf ++ pre))
        (concatFrames ((suf ++ pre) ++ [[]])) := by
      rw [hu]
      apply (emptyOne_general (a := [])
        (tail := concatFrames (suf ++ pre))).mpr
      exact ⟨rfl,by rw [concatFrames_tail_frame]⟩
    have hx2 : (suf ++ pre) ++ [[]] ≠ [] := by simp
    have hpost : Using (repeatRx rotateOne suf.length)
        (concatFrames ((suf ++ pre) ++ [[]]))
        (concatFrames (pre ++ [] :: suf)) := by
      apply (repeat_rotate_iff hx2 suf.length).mpr
      rw [rotate_suffix]
      simp [List.cons_append]
    exact ⟨_,hpre,seq_iff.mpr ⟨_,hempty,hpost⟩⟩

def maxReg : Multi → Nat
  | .skip => 0
  | .put i _ => i
  | .get i _ => i
  | .empty i => i
  | .seq p q => max (maxReg p) (maxReg q)
  | .alt p q => max (maxReg p) (maxReg q)
  | .star p => maxReg p

def width (p : Multi) : Nat := maxReg p + 1

def uses : Multi → Nat → Prop
  | .skip, _ => False
  | .put i _, j => j = i
  | .get i _, j => j = i
  | .empty i, j => j = i
  | .seq p q, j => uses p j ∨ uses q j
  | .alt p q, j => uses p j ∨ uses q j
  | .star p, j => uses p j

theorem uses_lt_width : ∀ {p i}, uses p i → i < width p := by
  intro p
  induction p with
  | skip => simp [uses]
  | put j b =>
    intro i h
    simp only [uses] at h
    subst i
    simp [width, maxReg]
  | get j b =>
    intro i h
    simp only [uses] at h
    subst i
    simp [width, maxReg]
  | empty j =>
    intro i h
    simp only [uses] at h
    subst i
    simp [width, maxReg]
  | seq p q ihp ihq =>
    intro i h
    rcases h with h | h
    · have := ihp h
      have hi : i ≤ maxReg p := by
        apply Nat.le_of_lt_succ
        simpa [width] using this
      change i < Nat.succ (max (maxReg p) (maxReg q))
      exact Nat.lt_succ_of_le (Nat.le_trans hi (Nat.le_max_left _ _))
    · have := ihq h
      have hi : i ≤ maxReg q := by
        apply Nat.le_of_lt_succ
        simpa [width] using this
      change i < Nat.succ (max (maxReg p) (maxReg q))
      exact Nat.lt_succ_of_le (Nat.le_trans hi (Nat.le_max_right _ _))
  | alt p q ihp ihq =>
    intro i h
    rcases h with h | h
    · have := ihp h
      have hi : i ≤ maxReg p := by
        apply Nat.le_of_lt_succ
        simpa [width] using this
      change i < Nat.succ (max (maxReg p) (maxReg q))
      exact Nat.lt_succ_of_le (Nat.le_trans hi (Nat.le_max_left _ _))
    · have := ihq h
      have hi : i ≤ maxReg q := by
        apply Nat.le_of_lt_succ
        simpa [width] using this
      change i < Nat.succ (max (maxReg p) (maxReg q))
      exact Nat.lt_succ_of_le (Nat.le_trans hi (Nat.le_max_right _ _))
  | star p ih =>
    intro i h
    exact ih h

def regex : Nat → Multi → Rx
  | _, .skip => .unit
  | n, .put i b => atParts i (n - i - 1) (putOne b)
  | n, .get i b => atParts i (n - i - 1) (getOne b)
  | n, .empty i => atParts i (n - i - 1) emptyOne
  | n, .seq p q => .seq (regex n p) (regex n q)
  | n, .alt p q => .plus (regex n p) (regex n q)
  | n, .star p => .star (regex n p)

def storeList (n : Nat) (s : Store) : List Bits :=
  (List.range n).map s

def storeBits (n : Nat) (s : Store) : Bits := concatFrames (storeList n s)

def storePrefix (i : Nat) (s : Store) : List Bits :=
  (List.range i).map s

def storeSuffix (n i : Nat) (s : Store) : List Bits :=
  (List.map (fun j => i + 1 + j) (List.range (n - i - 1))).map s

theorem range_split {n i : Nat} (hi : i < n) :
    List.range n = List.range i ++ [i] ++
      List.map (fun j => i + 1 + j) (List.range (n - i - 1)) := by
  have hn : n = i + 1 + (n - i - 1) := by omega
  calc
    List.range n = List.range (i + 1 + (n - i - 1)) := congrArg List.range hn
    _ = List.range (i + 1) ++
        List.map (fun j => i + 1 + j) (List.range (n - i - 1)) := by
      exact List.range_add
    _ = List.range i ++ [i] ++
        List.map (fun j => i + 1 + j) (List.range (n - i - 1)) := by
      rw [List.range_succ (n := i)]

theorem map_set_range_lt (s : Store) (k i : Nat) (x : Bits)
    (hi : i ≤ k) :
    (List.range i).map (set s k x) = (List.range i).map s := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i ≤ k := by omega
    rw [List.range_succ, List.map_append, List.map_append, ih hi']
    have hlt : i < k := by omega
    simp [set, Nat.ne_of_lt hlt]

theorem map_set_range_succ (s : Store) (k m : Nat) (x : Bits) :
    (List.map (fun j => k + 1 + j) (List.range m)).map (set s k x) =
      (List.map (fun j => k + 1 + j) (List.range m)).map s := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_append, ih]
    simp [set]
    omega

theorem storeList_split {n i : Nat} (hi : i < n) (s : Store) :
    storeList n s = storePrefix i s ++ s i :: storeSuffix n i s := by
  unfold storeList storePrefix storeSuffix
  rw [range_split hi, List.map_append, List.map_append]
  simp [List.append_assoc]

theorem storeList_set {n i : Nat} (hi : i < n) (s : Store) (x : Bits) :
    storeList n (set s i x) = storePrefix i s ++ x :: storeSuffix n i s := by
  unfold storeList storePrefix storeSuffix
  rw [range_split hi, List.map_append, List.map_append]
  rw [map_set_range_lt s i i x (Nat.le_refl _), map_set_range_succ]
  simp [set, List.append_assoc]

theorem frameTape_inj {a b tail tail' : Bits}
    (h : frameTape a tail = frameTape b tail') :
    a = b ∧ tail = tail' := by
  induction a generalizing b tail tail' with
  | nil =>
    cases b with
    | nil =>
      simpa [frameTape_nil] using (List.cons.inj h).2
    | cons c y =>
      rw [frameTape_cons] at h
      cases h
  | cons c x ih =>
    cases b with
    | nil =>
      rw [frameTape_cons, frameTape_nil] at h
      cases h
    | cons d y =>
      rw [frameTape_cons, frameTape_cons] at h
      have h' := List.cons.inj (List.cons.inj h).2
      rcases h' with ⟨hcd,hxy⟩
      subst d
      obtain ⟨hxy',ht⟩ := ih hxy
      exact ⟨by simp [hxy'],ht⟩

theorem frameTape_ne_nil (a tail : Bits) : frameTape a tail ≠ [] := by
  cases a with
  | nil => simp [frameTape_nil]
  | cons b x => simp [frameTape_cons]

theorem concatFrames_inj : ∀ {xs ys : List Bits},
    concatFrames xs = concatFrames ys → xs = ys
  | [], [] => fun _ => rfl
  | [], b :: ys => by
      intro h
      have hb : frameTape b (concatFrames ys) = [] := by
        change frame b ++ concatFrames ys = []
        exact h.symm
      exact False.elim (frameTape_ne_nil _ _ hb)
  | a :: xs, [] => by
      intro h
      have ha : frameTape a (concatFrames xs) = [] := by
        change frame a ++ concatFrames xs = []
        exact h
      exact False.elim (frameTape_ne_nil _ _ ha)
  | a :: xs, b :: ys => by
      intro h
      have h' : frameTape a (concatFrames xs) =
          frameTape b (concatFrames ys) := by
        change frame a ++ concatFrames xs = frame b ++ concatFrames ys at h
        exact h
      obtain ⟨hab,ht⟩ := frameTape_inj h'
      subst b
      have hxy : xs = ys := concatFrames_inj ht
      simp [hxy]

theorem storeList_get {n i : Nat} (hi : i < n) (s : Store) :
    (storeList n s)[i]'(by simp [storeList, hi]) = s i := by
  unfold storeList
  have hmap : i < ((List.range n).map s).length := by simp [hi]
  rw [List.getElem_map (h := hmap)]
  rw [List.getElem_range (by simpa)]

theorem storeList_get? {n i : Nat} (hi : i < n) (s : Store) :
    (storeList n s)[i]? = some (s i) := by
  rw [List.getElem?_eq_getElem (by simp [storeList, hi])]
  exact congrArg some (storeList_get hi s)

def bounded (n : Nat) (s : Store) : Prop :=
  ∀ j, n ≤ j → s j = []

theorem blank_bounded (n : Nat) : bounded n blank := by
  intro j hj
  rfl

theorem single_bounded {n : Nat} (hn : 1 ≤ n) (x : Bits) :
    bounded n (single x) := by
  intro j hj
  unfold single set blank
  by_cases h : j = 0
  · subst j
    omega
  · simp [h]

theorem set_bounded {n i : Nat} (hi : i < n) {s : Store}
    (hs : bounded n s) (x : Bits) : bounded n (set s i x) := by
  intro j hj
  unfold set
  by_cases h : j = i
  · subst j
    omega
  · simp [h, hs j hj]

theorem storeList_eq_of_bounded {n : Nat} {s t : Store}
    (hs : bounded n s) (ht : bounded n t)
    (hlist : storeList n s = storeList n t) : s = t := by
  funext j
  by_cases hj : j < n
  · have hopt := congrArg (fun l : List Bits => l[j]?) hlist
    have hst : some (s j) = some (t j) :=
      (storeList_get? hj s).symm.trans (hopt.trans (storeList_get? hj t))
    exact Option.some.inj hst
  · have hj' : n ≤ j := Nat.le_of_not_gt hj
    exact (hs j hj').trans (ht j hj').symm

theorem exec_bounded {n : Nat} {p : Multi}
    (huse : ∀ {i}, uses p i → i < n) {s t : Store}
    (hs : bounded n s) (he : Exec p s t) : bounded n t := by
  induction p generalizing s t with
  | skip => exact he ▸ hs
  | put i b =>
    have hi : i < n := huse (by rfl)
    subst t
    exact set_bounded hi hs _
  | get i b =>
    have hi : i < n := huse (by rfl)
    obtain ⟨x,hx,rfl⟩ := he
    exact set_bounded hi hs _
  | empty i =>
    obtain ⟨hi,ht⟩ := he
    exact ht ▸ hs
  | seq p q ihp ihq =>
    obtain ⟨u,hp,hq⟩ := he
    apply ihq (fun h => huse (Or.inr h)) (ihp (fun h => huse (Or.inl h)) hs hp) hq
  | alt p q ihp ihq =>
    rcases he with he | he
    · exact ihp (fun h => huse (Or.inl h)) hs he
    · exact ihq (fun h => huse (Or.inr h)) hs he
  | star p ih =>
    induction he with
    | stop => exact hs
    | next h _ ihpath =>
      exact ihpath (ih (fun h => huse h) hs h)

theorem put_equiv {n i : Nat} (hi : i < n) (b : Bool)
    {s t : Store} (hs : bounded n s) (ht : bounded n t) :
    Using (regex n (.put i b)) (storeBits n s) (storeBits n t) ↔
      Exec (.put i b) s t := by
  change Using (atParts i (n - i - 1) (putOne b))
      (concatFrames (storeList n s)) (concatFrames (storeList n t)) ↔
      t = set s i (s i ++ [b])
  rw [storeList_split hi s]
  have hpre : (storePrefix i s).length = i := by simp [storePrefix]
  have hsuf : (storeSuffix n i s).length = n - i - 1 := by
    simp [storeSuffix]
  have hA := atPut_iff (pre := storePrefix i s)
    (suf := storeSuffix n i s) (a := s i) (q := concatFrames (storeList n t)) b
  have hA' : Using (atParts i (n - i - 1) (putOne b))
      (concatFrames (storePrefix i s ++ s i :: storeSuffix n i s))
      (concatFrames (storeList n t)) ↔
      concatFrames (storeList n t) =
        concatFrames (storePrefix i s ++ (s i ++ [b]) :: storeSuffix n i s) := by
    simpa [hpre,hsuf] using hA
  rw [hA']
  constructor
  · intro h
    have hset := storeList_set hi s (s i ++ [b])
    have hlist : storeList n t = storeList n (set s i (s i ++ [b])) := by
      apply concatFrames_inj
      rw [hset]
      exact h
    exact storeList_eq_of_bounded ht (set_bounded hi hs _) hlist
  · intro h
    subst t
    rw [storeList_set hi s (s i ++ [b])]

theorem set_eq_self {s : Store} {i : Nat} {x : Bits}
    (h : s i = x) : set s i x = s := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [set, h]
  · simp [set, hj]

theorem put_output {n i : Nat} (hi : i < n) (b : Bool)
    {s : Store} (_hs : bounded n s) {u : Bits} :
    Using (regex n (.put i b)) (storeBits n s) u ↔
      u = storeBits n (set s i (s i ++ [b])) := by
  change Using (atParts i (n - i - 1) (putOne b))
      (concatFrames (storeList n s)) u ↔ _
  rw [storeList_split hi s]
  have hpre : (storePrefix i s).length = i := by simp [storePrefix]
  have hsuf : (storeSuffix n i s).length = n - i - 1 := by
    simp [storeSuffix]
  have hA := atPut_iff (pre := storePrefix i s)
    (suf := storeSuffix n i s) (a := s i) (q := u) b
  have hA' : Using (atParts i (n - i - 1) (putOne b))
      (concatFrames (storePrefix i s ++ s i :: storeSuffix n i s)) u ↔
      u = concatFrames (storePrefix i s ++ (s i ++ [b]) :: storeSuffix n i s) := by
    simpa [hpre,hsuf] using hA
  rw [hA']
  simp only [storeBits]
  rw [storeList_set hi s (s i ++ [b])]

theorem get_output {n i : Nat} (hi : i < n) (b : Bool)
    {s : Store} (_hs : bounded n s) {u : Bits} :
    Using (regex n (.get i b)) (storeBits n s) u ↔
      ∃ x, s i = b :: x ∧ u = storeBits n (set s i x) := by
  change Using (atParts i (n - i - 1) (getOne b))
      (concatFrames (storeList n s)) u ↔ _
  rw [storeList_split hi s]
  have hpre : (storePrefix i s).length = i := by simp [storePrefix]
  have hsuf : (storeSuffix n i s).length = n - i - 1 := by
    simp [storeSuffix]
  have hA := atGet_iff (pre := storePrefix i s)
    (suf := storeSuffix n i s) (a := s i) (q := u) b
  have hA' : Using (atParts i (n - i - 1) (getOne b))
      (concatFrames (storePrefix i s ++ s i :: storeSuffix n i s)) u ↔
      ∃ x, s i = b :: x ∧
        u = concatFrames (storePrefix i s ++ x :: storeSuffix n i s) := by
    simpa [hpre,hsuf] using hA
  rw [hA']
  constructor
  · rintro ⟨x,hx,hu⟩
    refine ⟨x,hx,?_⟩
    change u = concatFrames (storeList n (set s i x))
    rw [storeList_set hi s x]
    exact hu
  · rintro ⟨x,hx,hu⟩
    refine ⟨x,hx,?_⟩
    change u = concatFrames (storeList n (set s i x)) at hu
    rw [storeList_set hi s x] at hu
    exact hu

theorem empty_output {n i : Nat} (hi : i < n)
    {s : Store} (_hs : bounded n s) {u : Bits} :
    Using (regex n (.empty i)) (storeBits n s) u ↔
      s i = [] ∧ u = storeBits n s := by
  change Using (atParts i (n - i - 1) emptyOne)
      (concatFrames (storeList n s)) u ↔ _
  rw [storeList_split hi s]
  have hpre : (storePrefix i s).length = i := by simp [storePrefix]
  have hsuf : (storeSuffix n i s).length = n - i - 1 := by
    simp [storeSuffix]
  have hA := atEmpty_iff (pre := storePrefix i s)
    (suf := storeSuffix n i s) (a := s i) (q := u)
  have hA' : Using (atParts i (n - i - 1) emptyOne)
      (concatFrames (storePrefix i s ++ s i :: storeSuffix n i s)) u ↔
      s i = [] ∧ u = concatFrames (storePrefix i s ++ [] :: storeSuffix n i s) := by
    simpa [hpre,hsuf] using hA
  rw [hA']
  constructor
  · rintro ⟨hx,hu⟩
    refine ⟨hx,?_⟩
    have hset : set s i [] = s := set_eq_self hx
    have hu' : u = concatFrames (storeList n (set s i [])) := by
      rw [storeList_set hi s []]
      exact hu
    rw [hset] at hu'
    exact hu'
  · rintro ⟨hx,hu⟩
    refine ⟨hx,?_⟩
    have hset : set s i [] = s := set_eq_self hx
    have hu' : u = concatFrames (storeList n s) := hu
    rw [← hset] at hu'
    rw [storeList_set hi s []] at hu'
    exact hu'

theorem skip_output {n : Nat} {s : Store} {u : Bits} :
    Using (regex n .skip) (storeBits n s) u ↔ u = storeBits n s := by
  change Using .unit (storeBits n s) u ↔ _
  simp [Using, matchesLog, replay, eq_comm]

theorem relation {n : Nat} {p : Multi}
    (huse : ∀ {i}, uses p i → i < n) {s : Store}
    (hs : bounded n s) (u : Bits) :
    Using (regex n p) (storeBits n s) u ↔
      ∃ t, bounded n t ∧ Exec p s t ∧ u = storeBits n t := by
  induction p generalizing n s u with
  | skip =>
    constructor
    · intro h
      have hu := skip_output.mp h
      exact ⟨s,hs,rfl,hu⟩
    · rintro ⟨t,ht,he,hu⟩
      change t = s at he
      subst t
      exact skip_output.mpr hu
  | put i b =>
    have hi : i < n := huse (by rfl)
    constructor
    · intro h
      have hu := (put_output hi b hs).mp h
      exact ⟨set s i (s i ++ [b]),set_bounded hi hs _,rfl,hu⟩
    · rintro ⟨t,ht,he,hu⟩
      change t = set s i (s i ++ [b]) at he
      subst t
      exact (put_output hi b hs).mpr hu
  | get i b =>
    have hi : i < n := huse (by rfl)
    constructor
    · intro h
      obtain ⟨x,hx,hu⟩ := (get_output hi b hs).mp h
      exact ⟨set s i x,set_bounded hi hs _,⟨x,hx,rfl⟩,hu⟩
    · rintro ⟨t,ht,he,hu⟩
      obtain ⟨x,hx,htx⟩ := he
      change t = set s i x at htx
      subst t
      exact (get_output hi b hs).mpr ⟨x,hx,hu⟩
  | empty i =>
    have hi : i < n := huse (by rfl)
    constructor
    · intro h
      obtain ⟨hx,hu⟩ := (empty_output hi hs).mp h
      exact ⟨s,hs,⟨hx,rfl⟩,hu⟩
    · rintro ⟨t,ht,he,hu⟩
      change s i = [] ∧ t = s at he
      rcases he with ⟨hx,rfl⟩
      exact (empty_output hi hs).mpr ⟨hx,hu⟩
  | seq p q ihp ihq =>
    have hpuse : ∀ {i}, uses p i → i < n := fun h => huse (Or.inl h)
    have hquse : ∀ {i}, uses q i → i < n := fun h => huse (Or.inr h)
    change Using (.seq (regex n p) (regex n q)) (storeBits n s) u ↔ _
    rw [seq_iff]
    constructor
    · rintro ⟨v,hp,hq⟩
      obtain ⟨m,hm,hepm,hv⟩ := (ihp hpuse hs v).mp hp
      rw [hv] at hq
      obtain ⟨t,ht,heqt,hu⟩ := (ihq hquse hm u).mp hq
      exact ⟨t,ht,⟨m,hepm,heqt⟩,hu⟩
    · rintro ⟨t,ht,⟨m,hepm,heqt⟩,hu⟩
      have hm : bounded n m := exec_bounded hpuse hs hepm
      have hp := (ihp hpuse hs (storeBits n m)).mpr
        ⟨m,hm,hepm,rfl⟩
      have hq := (ihq hquse hm u).mpr ⟨t,ht,heqt,hu⟩
      exact ⟨storeBits n m,hp,hq⟩
  | alt p q ihp ihq =>
    have hpuse : ∀ {i}, uses p i → i < n := fun h => huse (Or.inl h)
    have hquse : ∀ {i}, uses q i → i < n := fun h => huse (Or.inr h)
    change Using (.plus (regex n p) (regex n q)) (storeBits n s) u ↔ _
    rw [plus_iff]
    constructor
    · intro h
      rcases h with h | h
      · obtain ⟨t,ht,he,hu⟩ := (ihp hpuse hs u).mp h
        exact ⟨t,ht,Or.inl he,hu⟩
      · obtain ⟨t,ht,he,hu⟩ := (ihq hquse hs u).mp h
        exact ⟨t,ht,Or.inr he,hu⟩
    · rintro ⟨t,ht,he,hu⟩
      rcases he with he | he
      · exact Or.inl ((ihp hpuse hs u).mpr ⟨t,ht,he,hu⟩)
      · exact Or.inr ((ihq hquse hs u).mpr ⟨t,ht,he,hu⟩)
  | star p ih =>
    have hpuse : ∀ {i}, uses p i → i < n := fun h => huse h
    change Using (.star (regex n p)) (storeBits n s) u ↔ _
    rw [star_iff]
    constructor
    · intro hpath
      exact Path.rec
        (motive := fun x y _ => ∀ s, x = storeBits n s → bounded n s →
          ∃ t, bounded n t ∧ Path (Exec p) s t ∧ y = storeBits n t)
        (stop := by
          intro z s hzs hs
          exact ⟨s,hs,.stop,hzs⟩)
        (next := by
          intro x y z hstep hrest ihpath s hsx hs
          rw [hsx] at hstep
          obtain ⟨m,hm,hepm,hy⟩ := (ih hpuse hs y).mp hstep
          rw [hy] at hrest
          obtain ⟨t,ht,hepath,hu⟩ := ihpath m hy hm
          exact ⟨t,ht,.next hepm hepath,hu⟩)
        hpath s rfl hs
    · rintro ⟨t,ht,hpath,hu⟩
      subst u
      exact Path.rec
        (motive := fun s t _ => bounded n s →
          Path (Using (regex n p)) (storeBits n s) (storeBits n t))
        (stop := by
          intro s hs
          exact .stop)
        (next := by
          intro s t v hstep hrest ihpath hs
          have hv := exec_bounded hpuse hs hstep
          have hstep' := (ih hpuse hs (storeBits n t)).mpr
            ⟨t,hv,hstep,rfl⟩
          exact .next hstep' (ihpath hv))
        hpath hs

theorem concatFrames_replicate_nil (k : Nat) :
    concatFrames (List.replicate k []) = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change [false] ++ concatFrames (List.replicate k []) =
      false :: List.replicate k false
    rw [ih]
    rfl

theorem map_range_const {α : Type} (n : Nat) (c : α) :
    (List.range n).map (fun _ => c) = List.replicate n c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.comp_def]
    change c :: (List.range n).map (fun _ => c) =
      c :: List.replicate n c
    rw [ih]

theorem storeList_blank (n : Nat) :
    storeList n blank = List.replicate n [] := by
  unfold storeList blank
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.comp_def]
    change [] :: (List.range n).map (fun _ => ([] : List Bool)) =
      [] :: List.replicate n []
    rw [ih]

theorem storeList_single {n : Nat} (hn : 1 ≤ n) (x : Bits) :
    storeList n (single x) = x :: List.replicate (n - 1) [] := by
  cases n with
  | zero => omega
  | succ n =>
    rw [storeList, List.range_succ_eq_map]
    have htail :
        (List.map (fun j => (single x) (j + 1)) (List.range n)) =
          List.replicate n [] := by
      have heq : (fun j => (single x) (j + 1)) = (fun _ => ([] : Bits)) := by
        funext j
        simp [single, set, blank]
      rw [heq, map_range_const]
    simp only [Nat.succ_sub_one, List.map_cons, List.map_map]
    change (single x) 0 ::
      (List.map (fun j => (single x) (j + 1)) (List.range n)) =
      x :: List.replicate n []
    rw [htail]
    simp [single, set]

theorem storeBits_single {n : Nat} (hn : 1 ≤ n) (x : Bits) :
    storeBits n (single x) = frame x ++ List.replicate (n - 1) false := by
  rw [storeBits, storeList_single hn x, concatFrames]
  rw [concatFrames_replicate_nil]

theorem storeBits_blank (n : Nat) :
    storeBits n blank = List.replicate n false := by
  rw [storeBits, storeList_blank, concatFrames_replicate_nil]

def fullRegex (p : Multi) : Rx :=
  let n := width p
  .seq (putBits (List.replicate (n - 1) false))
    (.seq (regex n p) (getBits (List.replicate n false)))

def controller (p : Multi) : Source.Controller :=
  Source.compile (fullRegex p)

theorem full_using_iff (p : Multi) (x : Bits) :
    Using (fullRegex p) (frame x) [] ↔ Exec p (single x) blank := by
  let n := width p
  have hn : 1 ≤ n := by simp [n, width]
  have hu : bounded n (single x) := single_bounded hn x
  have hpuse : ∀ {i}, uses p i → i < n := by
    intro i hi
    exact uses_lt_width hi
  rw [fullRegex]
  rw [seq_iff]
  constructor
  · rintro ⟨u,hinit,hbody⟩
    obtain ⟨v,hprog,hfinish⟩ := seq_iff.mp hbody
    have hinit' := put_bits.mp hinit
    change frame x ++ List.replicate (n - 1) false = u at hinit'
    have hv : u = storeBits n (single x) := by
      rw [storeBits_single hn x]
      exact hinit'.symm
    rw [hv] at hprog
    obtain ⟨t,ht,he, hvt⟩ := (relation hpuse hu v).mp hprog
    have hfinish' := get_bits.mp hfinish
    have hvblank : v = storeBits n blank := by
      rw [storeBits_blank]
      simpa using hfinish'
    have hlist : storeList n t = storeList n blank := by
      apply concatFrames_inj
      calc
        concatFrames (storeList n t) = v := hvt.symm
        _ = storeBits n blank := hvblank
        _ = concatFrames (storeList n blank) := by rfl
    have htblank := storeList_eq_of_bounded ht (blank_bounded n) hlist
    simpa [htblank] using he
  · intro he
    have hprog := (relation hpuse hu (storeBits n blank)).mpr
      ⟨blank,blank_bounded n,he,rfl⟩
    refine ⟨storeBits n (single x), put_bits.mpr ?_, ?_⟩
    · rw [storeBits_single hn x]
    · refine seq_iff.mpr ⟨storeBits n blank,hprog,?_⟩
      change Using (getBits (List.replicate n false))
        (storeBits n blank) []
      rw [storeBits_blank]
      exact get_bits.mpr (by simp)

theorem run_using (p : Multi) (x : Bits) :
    Queue.Runs (controller p).machine (controller p).machine.start (frame x) ↔
      Using (fullRegex p) (frame x) [] := by
  rw [Source.runs_log]
  unfold controller
  change (∃ w, Source.accepts (Source.compile (fullRegex p)).machine w ∧
      replay w (frame x) = some []) ↔ _
  unfold Using
  apply exists_congr
  intro w
  exact and_congr (Source.correct (fullRegex p) w) Iff.rfl

theorem one_queue (p : Multi) :
    ∃ C : Source.Controller, ∀ x : Source.Bits,
      Exec p (single x) blank ↔
        Queue.Runs C.machine C.machine.start (frame x) := by
  refine ⟨controller p, ?_⟩
  intro x
  exact (full_using_iff p x).symm.trans (run_using p x).symm

end Matching.Adversary.Run
