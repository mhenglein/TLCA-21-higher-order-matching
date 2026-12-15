import CallbackGate

namespace Matching.Callback

def offered (s : Word m) (x : Vector m) : Row m :=
  fun j => if j ∈ s then throughAt (x j) else constantAt (x j)

variable {m : Nat} {s w a b : Word m} {z : Vector m} {p j : Fin m}

theorem past (h : Covered s w) (z : Vector m) :
    chain (offered s z) w = identity := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [chain,ih (fun _ e => h (List.mem_cons_of_mem _ e)),offered,ite_eq_left (h List.mem_cons_self)]
    rfl

theorem front (e : thin s w = p :: a) (z : Vector m) (x : Cell) :
    along (offered s z) w x = z p := by
  induction w with
  | nil => cases e
  | cons j w ih =>
    rw [thin] at e
    rw [cons]
    split at e
    · next h =>
      rw [ih e,offered,ite_eq_left h]; rfl
    · next h =>
      cases e
      rw [offered,ite_eq_right h]; rfl

theorem gate_call {F : Row m → Unary}
    (v : ∀ x, Visits w (fun r => run (F r) x)) (j : Fin m) :
    Visits (j :: w) (fun r => ask (r j) (F r)) := by
  intro s z p a e
  rw [thin] at e
  change ask (offered s z j) (F (offered s z)) = _
  split at e
  · next h =>
    have u : offered s z j = throughAt (z j) := ite_eq_left h
    rw [u]; exact v (z j) s z p a e
  · next h =>
    cases e
    have u : offered s z j = constantAt (z j) := ite_eq_right h
    rw [u]; rfl

theorem gate_pivot (a : Word m) (p : Fin m) (b : Word m) :
    Visits (a ++ p :: b) (fun r => pivot r a p b) := by
  induction a with
  | nil =>
    apply gate_call (F := fun r => chain r b)
    intro x s z j c e
    exact front e z x
  | cons j a ih =>
    change Visits (j :: (a ++ p :: b))
      (fun r => ask (r j) (reset (pivot r a p b)))
    exact gate_call (F := fun r => reset (pivot r a p b)) (fun _ => ih) j

theorem at_end (h : Covered s (a ++ p :: b)) (z : Vector m) :
    pivot (offered s z) a p b = z p := by
  have v : p ∈ s := h (List.mem_append_right _ List.mem_cons_self)
  have e : offered s z p = throughAt (z p) := ite_eq_left v
  have c : Covered s a := fun _ t => h (List.mem_append_left _ t)
  have g : Covered s b := fun _ t => h (List.mem_append_right _ (List.mem_cons_of_mem _ t))
  rw [pivot,along,past c,past g,e]
  rfl

theorem short_pivot (r : Row m) (j p : Fin m) (a b : Word m) :
    Returns r j p (a ++ p :: b) (short (gates (fun s => pivot s a p b)) r j) :=
  short_return (gate_pivot _ _ _) (fun _ h z => at_end h z)
    (List.mem_append_right _ List.mem_cons_self) r j

theorem short_leaf (r : Row m) (j : Fin m) (w : Word m) (x : Cell) :
    short (gates (fun s => along s w x)) r j = along r (thin [] w) x := by
  refine short_const (w := w) (y := fun s => along s w x) (fun _ z _ _ e => front e z x) ?_ r j
  intro s u z
  change along (offered s z) w x = x
  rw [along,past u]; rfl

end Matching.Callback
