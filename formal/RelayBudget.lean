import RelayStrategy

/-! In addition to a mask support, pay one unit for each distinct
ink visible in the full output. A covering list suffices. A split
allows one entry of that list to be removed after washing. -/
namespace Matching.Relay

open Profile (Mask Keeps full)

def Smaller (x y : Cell) := ∀ c, y.1 = some c →
  ∃ b, x.1 = some b ∧ b.size ≤ c.size ∧ (b.size = c.size → x = y)

theorem Smaller.refl (x : Cell) : Smaller x x := fun c e => ⟨c,e,Nat.le_refl _,fun _ => rfl⟩

theorem Smaller.trans {x y z : Cell} (p : Smaller x y) (q : Smaller y z) : Smaller x z := by
  intro c h
  obtain ⟨b,f,l,r⟩ := q c h
  obtain ⟨a,g,u,s⟩ := p b f
  exact ⟨a,g,Nat.le_trans u l,fun e => (s (by omega)).trans (r (by omega))⟩

theorem sandwich {x y : Cell} (h : Smaller x y) (p : Smaller y x) {c : Print}
    (e : y.1 = some c) : x = y := by
  obtain ⟨b,f,l,r⟩ := h c e
  obtain ⟨a,g,u,_⟩ := p b f
  rw [e] at g; cases g
  exact r (Nat.le_antisymm l u)

def Pays (s : Mask → Cell) (c : Print) :=
  ∃ (L : List Nat) (B : List Ink), c.inks ⊆ B ∧ L.length + B.length ≤ c.size ∧
    ∀ m, Keeps m L → s m = s full

def GoodAt (s : Mask → Cell) :=
  (∀ m, Smaller (s m) (s full)) ∧ ∀ c, (s full).1 = some c → Pays s c

theorem fewer {c : Print} (u : Split c) {B : List Ink} (h : c.inks ⊆ B) :
    ∃ M : List Ink, c.wash.inks ⊆ M ∧ M.length < B.length := by
  obtain ⟨a,x,b,y,d,e⟩ := u
  refine ⟨(B.erase a).map clear,?_,?_⟩
  · intro j p
    rw [Print.inks_wash] at p
    obtain ⟨k,m,rfl⟩ := List.mem_map.mp p
    by_cases t : k = a
    · subst k; rw [e]
      exact List.mem_map_of_mem ((List.mem_erase_of_ne (Ne.symm d)).mpr (h y))
    · exact List.mem_map_of_mem ((List.mem_erase_of_ne t).mpr (h m))
  · rw [List.length_map,List.length_erase_of_mem (h x)]
    have v := List.length_pos_of_mem (h x)
    omega

variable {s t : Mask → Cell}

theorem fixed (x : Cell) : GoodAt (fun _ => x) :=
  ⟨fun _ => Smaller.refl x,fun c _ => ⟨[],c.inks,fun _ m => m,by simp [Print.size],fun _ _ => rfl⟩⟩

theorem GoodAt.bound (h : GoodAt s) {c : Print} (e : (s full).1 = some c) :
    ∃ L : List Nat, L.length < c.size ∧ ∀ m, Keeps m L → s m = s full := by
  obtain ⟨L,B,w,b,p⟩ := h.2 _ e
  have := List.length_pos_of_mem (w c.mem)
  exact ⟨L,by omega,p⟩

theorem GoodAt.attach (h : GoodAt s) (p : GoodAt t) (a : Ty) :
    GoodAt (fun m => Relay.attach (s m) a (t m)) := by
  constructor
  · intro m c e
    obtain ⟨x,y,f,g,rfl⟩ := peel e
    obtain ⟨u,l,d,w⟩ := h.1 m x f
    obtain ⟨v,r,k,z⟩ := p.1 m y g
    refine ⟨u.join v,?_,?_,?_⟩
    · change combine (s m).1 (t m).1 = _
      rw [l,r]; rfl
    · rw [Print.size_join,Print.size_join]; omega
    · rw [Print.size_join,Print.size_join]
      intro q
      dsimp only
      rw [w (by omega),z (by omega)]
  · intro c e
    obtain ⟨x,y,f,g,rfl⟩ := peel e
    obtain ⟨L,B,v,d,w⟩ := h.2 x f
    obtain ⟨M,J,u,k,z⟩ := p.2 y g
    refine ⟨L ++ M,B ++ J,?_,?_,?_⟩
    · intro i n
      rw [Print.inks_join] at n
      exact (List.mem_append.mp n).elim (fun m => List.mem_append_left J (v m))
        (fun m => List.mem_append_right B (u m))
    · rw [List.length_append,List.length_append,Print.size_join]; omega
    · intro m l
      dsimp only
      rw [w m (fun _ i => l _ (List.mem_append_left _ i)),
        z m (fun _ i => l _ (List.mem_append_right _ i))]

end Matching.Relay
