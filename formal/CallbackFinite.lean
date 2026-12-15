import CallbackInspect

namespace Matching.Callback

abbrev Vector (m : Nat) := Fin m → Cell
abbrev Gates (m : Nat) := Word m → Vector m → Cell
abbrev Host (m : Nat) := Row m → Cell

def throughAt (x : Cell) : Query :=
  ⟨fun f => f x.1,fun s f => f (x.2 s)⟩

def constantAt (x : Cell) : Query :=
  ⟨fun _ => x.1,fun s _ => x.2 s⟩

def gates (y : Host m) : Gates m :=
  fun s z => y (fun j => if j ∈ s then throughAt (z j) else constantAt (z j))

def Covered (s w : Word m) := w ⊆ s

def Visits (w : Word m) (y : Host m) :=
  ∀ s z p a, thin s w = p :: a → gates y s z = z p

variable {i d m : Nat} {s w a b : Word m} {p j : Fin m} {r : Row m}

theorem thin_nil : thin s w = [] ↔ Covered s w := by
  constructor
  · intro e j u
    apply Classical.byContradiction
    intro t
    have g := thin_mem.mpr ⟨u,t⟩
    rw [e] at g; cases g
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j u
    obtain ⟨x,n⟩ := thin_mem.mp u
    exact n (h x)

theorem thin_nodup (s w : Word m) : (thin s w).Nodup := by
  induction w generalizing s with
  | nil => exact List.nodup_nil
  | cons j w ih =>
    rw [thin]
    split
    · exact ih _
    · exact List.nodup_cons.mpr ⟨fun e => (thin_mem.mp e).2 List.mem_cons_self,ih _⟩

theorem thin_length (s w : Word m) : (thin s w).length ≤ m := by
  have e : thin s w ⊆ List.finRange m := by intro i _; simp
  simpa using (thin_nodup s w).length_le_of_subset e

theorem thin_skip (e : thin s w = p :: a) : thin (p :: s) w = a := by
  induction w with
  | nil => cases e
  | cons j w ih =>
    rw [thin] at e
    split at e
    · next h => rw [thin,ite_eq_left (List.mem_cons_of_mem _ h)]; exact ih e
    · cases e
      rw [thin,ite_eq_left List.mem_cons_self]

theorem thin_add (e : thin s w = a) : Covered (a.reverse ++ s) w := by
  intro j u
  by_cases g : j ∈ s
  · exact List.mem_append_right _ g
  · subst a; exact List.mem_append_left _ (List.mem_reverse.mpr (thin_mem.mpr ⟨u,g⟩))

theorem thin_at (a b : Word m) (e : p ∉ a) :
    thin [] (a ++ p :: b) = thin [] a ++ p :: thin (p :: (thin [] a).reverse) b := by
  rw [thin_join,List.append_nil,thin,ite_eq_right (fun t => e (thin_mem.mp (List.mem_reverse.mp t)).1)]

theorem thin_stop (n : ¬Open d r w) : ¬Open d r (thin [] w) :=
  fun g => n fun j m => g _ (thin_mem.mpr ⟨m,by simp⟩)

end Matching.Callback
