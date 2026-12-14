import MaskWordBlocks

/-! Open the one derivable column on four guards and arbitrary extra
calls on the two permutation rows. -/
namespace Matching.MaskWord

open Rows CallSource

abbrev Test (n : Nat) := Vec n × B

variable {n m k : Nat}

def Matches (w : Word n) (t : Tape n) (l : List (Test n)) :=
  ∀ q ∈ l, feed w q.1 q.2 = play q.1 t q.2

def Fits (m k : Nat) (f r : Word n) :=
  ∀ (l u : List (Test n)), 4 + l.length + u.length ≤ k →
    ∃ (s t : Tape n) (L : List (Tape n)), L.length = m ∧
      Matches f (s ++ L.flatten ++ t) l ∧ Matches r (s ++ L.reverse.flatten ++ t) u

def mixed (l u : List (Test n)) :=
  (l.map (fun q => (Row.plus,q))) ++ (u.map (fun q => (Row.minus,q)))

def table (w : Word n) (l u : List (Test n)) : Sample n ((mixed l u).length+4) where
  r := push .clean (push .start (push .last (push .plus (fun i => ((mixed l u).get i).1))))
  x := push (fun _ => id) (push (fun _ => id) (push (fun _ => id) (push (fun _ => id)
    (fun i => ((mixed l u).get i).2.1))))
  z := push a (push a (push a (push (check (List.finRange n) w) (fun i => ((mixed l u).get i).2.2))))

def locks (w : Word n) (l u : List (Test n)) : Guards (table w l u) :=
  ⟨0,Fin.succ 0,Fin.succ (Fin.succ 0),Fin.succ (Fin.succ (Fin.succ 0)),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {hk : 6 ≤ k} {Y : Fin 6 → Word n}

def reading (Y : Fin 6 → Word n) {d : Nat} (s : Sample n d) :=
  fun i => feed (Y (num (s.r i))) (s.x i) (s.z i)

theorem opened (p : Gives (grid M hk (env n m)) (T n) Y) {d : Nat}
    (s : Sample n d) (fit : d ≤ k) : Gives (Body s m fit) O (reading Y s) := by
  let j := fun i => num (s.r i)
  have e : Maps (grid M hk (env n m)) (Body s m fit) j := by
    rintro _ _ ⟨v,rfl⟩
    change Local s m s.z _ (fun i => supply n m (tag (num (s.r i))) v)
    simp only [tag_num]
    cases v with
    | vz => exact Local.left
    | vs v =>
      cases v with
      | vz => exact Local.right
      | vs i => cases i
  exact use_word (reindex (z := Body s m fit) p j @e) s.x
    (fun j => given_long (.arg j)) (given_long .outer)

theorem past_check (p : Gives (grid M hk (env n m)) (T n) Y)
    (ok : ∀ t, H n t (Y (num t)) = demand t) :
    check (List.finRange n) (Y (num .plus)) = goal ∧
      check (List.finRange n).reverse (Y (num .minus)) = goal ∧
      Fits m k (Y (num .plus)) (Y (num .minus)) := by
  let w := Y (num .plus)
  have each (l u : List (Test n)) (h : 4 + l.length + u.length ≤ k) :
      check (List.finRange n) w = goal ∧
      ∃ (s t : Tape n) (L : List (Tape n)), L.length = m ∧
        Matches w (s ++ L.flatten ++ t) l ∧
        Matches (Y (num .minus)) (s ++ L.reverse.flatten ++ t) u := by
    let b := table w l u
    let g := locks w l u
    have fit : (mixed l u).length+4 ≤ k := by
      simp only [mixed,List.length_append,List.length_map]
      omega
    have z : Locks g goal goal (reading Y b) :=
      ⟨(mark _).mp (ok .clean),ok .start,ok .last,ok .plus⟩
    obtain ⟨s,t,L,len,d⟩ := decompose (opened p b fit) z
    have first := d g.p (.inl g.rp)
    rw [g.xp,neutral] at first
    have point {r : Row} {q : Test n} (mem : (r,q) ∈ mixed l u)
        (v : r = .plus ∨ r = .minus) :
        feed (Y (num r)) q.1 q.2 = play q.1 (s ++ (order r L).flatten ++ t) q.2 := by
      obtain ⟨j,e⟩ := List.mem_iff_get.mp mem
      let i := j.succ.succ.succ.succ
      have a : b.r i = r := congrArg Prod.fst e
      have x : b.x i = q.1 := congrArg (fun p => p.2.1) e
      have y : b.z i = q.2 := congrArg (fun p => p.2.2) e
      have f := d i (a.symm ▸ v)
      simpa only [reading,a,x,y] using f
    refine ⟨first.symm.trans z.2.2.2,s,t,L,len,?_,?_⟩
    · intro q h
      exact point (List.mem_append_left _ (List.mem_map.mpr ⟨q,h,rfl⟩)) (.inl rfl)
    · intro q h
      exact point (List.mem_append_right _ (List.mem_map.mpr ⟨q,h,rfl⟩)) (.inr rfl)
  exact ⟨(each [] [] (by simp; omega)).1,ok .minus,fun l u h => (each l u h).2⟩

end Matching.MaskWord
