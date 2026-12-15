import RelaySwitch

/-! Interpret an actual argument normally, with all its outside heads
erased, or by the fixed default. Erasure and replacement use the
same plan at all masks and all calls of the argument. -/
namespace Matching.Relay

open Profile (Callback Mask)

variable {Γ : Ctx} {a : Ty} {i k : Nat}

def names : Deck Γ := fun x _ => origin _ (fun _ => .var x.level) []

def inkTerm (t : Tm Γ a) : Image a := run symbols names 0 t

theorem ink_safe (t : Tm Γ a) : Safe a (fun _ => inkTerm t) :=
  safe_run t (fun _ => symbols) (fun _ => names) 0 Safe.symbol (fun _ _ => Safe.name _ _ _)

theorem actual (t : Tm Γ a) (p : Paint) :
    (inkTerm t p).2 = eval rigid reflectVars t := act_eval rigid t reflectVars 0

theorem empty_point (a : Ty) : emptyPoint a = (zero hole.1 a,zero hole.2 a) := by
  induction a with
  | atom => rfl
  | arr a b _ ih => rw [emptyPoint,ih]; rfl

theorem stripped_run (t : Tm Γ a) :
    run blanks (fun _ _ _ => emptyPoint _) 0 t = fun _ => strip t := by
  funext p
  simp only [run,draw,on,atInk,blanks,empty_point]
  exact Prod.ext (act_eval (erased hole.1) t (outside _) 0)
    (act_eval (erased hole.2) t (outside _) 0)

theorem strip_safe (t : Tm Γ a) : Safe a (fun _ _ => strip t) := by
  have h := safe_run t (fun _ => blanks) (fun _ {_} _ _ _ => emptyPoint _) 0
    (fun a _ => Safe.blank a) (fun _ _ => Safe.blank _)
  simp only [stripped_run] at h
  exact h

def fallback (i k : Nat) : Point (Profile.Relay i k) :=
  ⟨fun w => supply (D := Paper) i k w (fun _ => id),
   fun w => supply (D := Tree) i k w (fun _ => id)⟩

theorem fallback_real (i k : Nat) : Real (Profile.Relay i k) (fun _ => fallback i k) :=
  fun _ _ _ _ _ _ _ h => once_rel h

theorem plug_tree (i k : Nat) (w : Tm Γ (Callback i k)) (e : Assignment Tree Γ) :
    eval rigid e (Profile.plug i k w) = supply i k (eval rigid e w) (fun _ => id) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih _

theorem fallback_tree (i k : Nat) (e : Assignment Tree Γ) :
    eval rigid e (Profile.defaultRelay i k) = (fallback i k).2 := by
  funext w
  exact plug_tree i k (.var .vz) (extend w e)

def swap (d : Nat) (t : Tm Γ (Profile.Relay i k)) (m : Mask) : Image (Profile.Relay i k) :=
  fun _ => if m d then strip t else fallback i k

theorem swap_safe (d : Nat) (t : Tm Γ (Profile.Relay i k)) :
    Safe (Profile.Relay i k) (swap d t) := by
  constructor
  · intro m
    unfold swap
    split
    · exact (strip_safe t).1 m
    · exact fallback_real _ _
  · intro s w r h p
    have eq : (fun m => use (paint (swap d t m) s) (w m) p) =
        choose d (fun m => runOne i k (w m p) (stripped t)) (fun m => once i k (w m p)) := by
      funext m
      simp only [use,paint,swap,choose,represents]
      cases m d <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> rfl
    rw [eq]
    exact switch_good d ⟨r,h⟩ p _

end Matching.Relay
