import MaskWordBody

/-! On forward rows a callback gets the suffix. In reverse it gets the
value accumulated from the left. Each step uses exactly one column of
actual inputs, with the same four forward guards. -/
namespace Matching.MaskWord

variable {n m k d : Nat} {s : Sample n d} {fit : d ≤ k} {g : Guards s}
  {x : Fin d → Vec m} {z : Fin d → B}

theorem blocks (p : ∀ j, Gives (Body s m fit) D (fun i => x i j))
    (l : Tape m) (q : Fin d → B)
    (u : Locks g a goal (fun i => play (x i) l (z i))) :
    Locks g a goal z ∧ ∃ L : List (Tape n), L.length = l.length ∧
      (∀ i, s.r i ≠ .minus → play (x i) l (z i) = play (s.x i) L.flatten (z i)) ∧
      (∀ i, s.r i = .minus → play (x i) l.reverse (q i) =
        play (s.x i) L.reverse.flatten (q i)) := by
  induction l generalizing q with
  | nil => exact ⟨u,[],rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  | cons j l ih =>
    let b := fun i => if s.r i = .minus then q i else play (x i) l (z i)
    have t : Locks g a goal (fun i => x i j (b i)) := by
      simp only [Locks,b,g.rc,g.rf,g.re,g.rp] <;> exact u
    obtain ⟨good,w,e⟩ := callback (q := b) (p j) t
    have h : Locks g a goal (fun i => play (x i) l (z i)) := by
      simpa [Locks,b,g.rc,g.rf,g.re,g.rp] using good
    obtain ⟨v,L,len,up,down⟩ := ih (fun i => x i j (q i)) h
    refine ⟨v,w :: L,by simp [len],?_,?_⟩
    · intro i ne
      have a := e i
      simp only [b,ite_eq_right ne] at a
      simp only [List.flatten_cons,join,play,a]
      rw [up i ne]
    · intro i eq
      have a := e i
      simp only [b,ite_eq_left eq] at a
      have d := down i eq
      simp only [List.reverse_cons,List.flatten_append,List.flatten_cons,List.flatten_nil,
        List.append_nil,join,play,id]
      rw [d,a]

theorem decompose {v : Fin d → B}
    (r : Gives (Body s m fit) O v) (u : Locks g goal goal v) :
    ∃ (l t : Tape n) (L : List (Tape n)), L.length = m ∧
      ∀ i, s.r i = .plus ∨ s.r i = .minus →
        v i = play (s.x i) (l ++ (order (s.r i) L).flatten ++ t) (s.z i) := by
  obtain ⟨l,x,y,p,h,e,w⟩ := enter r u
  let q := fun i => after (s.r i) (y i)
  obtain ⟨z,L,len,up,down⟩ := blocks p (List.finRange m) q w
  have c : Locks g a a y := by
    simp only [Locks,g.rc,g.rf,g.re,g.rp] at z
    exact ⟨z.1,z.2.1,(mark _).mp z.2.2.1,z.2.2.2⟩
  obtain ⟨t,a⟩ := exit_word h c
  refine ⟨l,t,L,by simpa using len,?_⟩
  intro i tag
  rw [e,join,join,← a]
  rcases tag with b | b
  · have b' := up i (by simp [b])
    rw [b] at b' ⊢
    exact congrArg (play (s.x i) l) b'
  · have b' := down i b
    simp only [q,b] at b'
    rw [b]
    exact congrArg (play (s.x i) l) b'

end Matching.MaskWord
