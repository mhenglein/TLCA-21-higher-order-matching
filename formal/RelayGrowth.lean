import RelayRoot

/-! Compare the callback on its supplied maps with the same callback
on identities. A successful change either keeps every old label and
adds a new head, or contains the output of a map ignoring its input. -/
namespace Matching.Relay

def Has (U : Ink → Prop) (c : Print) := ∃ j ∈ c.inks, U j

def ContainsReset (A : Cell → Prop) (c : Print) :=
  ∃ x v, A x ∧ x.1 = some v ∧ v.first ∈ c.inks ∧ v.size ≤ c.size ∧
    (v.size = c.size → v.first = c.first)

def Added (U : Ink → Prop) (c : Print) (t : Out) :=
  ∃ v, t = some v ∧ v.size < c.size ∧ v.inks ⊆ c.inks ∧ Has U c

def Change (U : Ink → Prop) (A : Cell → Prop) (f g : Cell) :=
  ∀ c, f.1 = some c → f = g ∨ ContainsReset A c ∨ Added U c g.1

variable {U : Ink → Prop} {A : Cell → Prop} {c v : Print}

theorem ContainsReset.grow (h : ContainsReset A v) (m : v.inks ⊆ c.inks) (l : v.size < c.size) :
    ContainsReset A c := by
  obtain ⟨x,z,p,e,k,q,_⟩ := h
  exact ⟨x,z,p,e,m k,by omega,by intro; omega⟩

theorem Added.bigger (h : Added U v t) (m : v.inks ⊆ c.inks) (l : v.size ≤ c.size) :
    Added U c t := by
  obtain ⟨z,p,e,k,j,u,w⟩ := h
  exact ⟨z,p,by omega,fun _ r => m (k r),j,m u,w⟩

theorem Print.on_left (x y : Print) : x.inks ⊆ (x.join y).inks :=
  fun _ h => List.mem_append_left y.inks h

theorem Print.on_right (x y : Print) : y.inks ⊆ (x.join y).inks :=
  fun _ h => List.mem_append_right x.inks h

theorem Print.subset {a b c d : Print} (u : a.inks ⊆ b.inks) (v : c.inks ⊆ d.inks) :
    (a.join c).inks ⊆ (b.join d).inks := by
  intro _ m
  rw [Print.inks_join] at m
  exact (List.mem_append.mp m).elim (fun h => b.on_left d (u h)) (fun h => b.on_right d (v h))

theorem change_view (U : Ink → Prop) (A : Cell → Prop) :
    Bridge (Change U A) (Change U A) where
  weak := fun h => h
  start := fun _ _ _ => .inl rfl
  quote := by
    intro s t p q h c e
    by_cases a : ContainsReset A c ∨ Added U c (wrap t).1
    · exact .inr a
    left
    apply wrap_same
    intro n
    apply (h n c ((p n).trans e)).resolve_right
    rw [q]
    exact a
  more := by
    intro f g x y p q a c e
    obtain ⟨u,v,b,d,rfl⟩ := peel e
    have l : u.size < (u.join v).size := by rw [Print.size_join]; have := v.pos; omega
    have r : v.size < (u.join v).size := by rw [Print.size_join]; have := u.pos; omega
    rcases p _ b with rfl | i | ⟨z,j,o,k,w,h,s⟩
    · rcases q _ d with rfl | i | ⟨z,j,o,k,w,h,s⟩
      · exact .inl rfl
      · exact .inr (.inl (i.grow (u.on_right v) r))
      · refine .inr (.inr ⟨u.join z,?_,?_,?_,w,u.on_right v h,s⟩)
        · change combine _ _ = _
          rw [b,j]; rfl
        · rw [Print.size_join,Print.size_join]; omega
        · exact Print.subset (fun _ m => m) k
    · exact .inr (.inl (i.grow (u.on_left v) l))
    · right
      rcases q _ d with rfl | i | ⟨t,j',o',k',_⟩
      · refine .inr ⟨z.join v,?_,?_,?_,w,u.on_left v h,s⟩
        · change combine _ _ = _
          rw [j,d]; rfl
        · rw [Print.size_join,Print.size_join]; omega
        · exact Print.subset k (fun _ m => m)
      · exact .inl (i.grow (u.on_right v) r)
      · refine .inr ⟨z.join t,?_,?_,?_,w,u.on_left v h,s⟩
        · change combine _ _ = _
          rw [j,j']; rfl
        · rw [Print.size_join,Print.size_join]; omega
        · exact Print.subset k k'

end Matching.Relay
