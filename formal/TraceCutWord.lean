import TraceCutBase

/-! Read the prefix of unary calls before the first rigid head.
The decomposition holds for all actions, including ones that
discard their input. The rest can depend on the action below
that head. -/
namespace Matching.TraceCut

open Choice (root)

def Prints (w : List Nat) (v : Paint → Spine) :=
  ∃ r : Paint → Spine, (∀ m, v m = w.foldr m (r m)) ∧
    ∀ n, ∃ c, ∀ m, root (r m n) = c

def Tracks : (a : Ty) → Tape a → (Paint → Obj a) → Prop
  | .atom _, w, v => Prints w v
  | .arr a b, f, g => ∀ u v, Tracks a u v → Tracks b (f u) (fun m => g m (v m))

variable {a : Ty} {Γ : Ctx} {i : Nat}

theorem fixed (a : Ty) (s : Paint → Spine) (h : ∀ n, ∃ c, ∀ m, root (s m n) = c) :
    Tracks a (quiet a) (fun m => (bridge a).up (s m)) := by
  induction a generalizing s with
  | atom => exact ⟨s,fun _ => rfl,h⟩
  | arr b c _ ih =>
    intro _ v _
    exact ih (fun m n => .app b (s m n) ((bridge b).down (v m) n)) h

theorem track (t : Tm Γ a) (e : Assignment Word Γ) (d : Paint → Assignment Tree Γ)
    (h : ∀ {b} (j : Var Γ b), Tracks b (e j) (fun m => d m j)) :
    Tracks a (eval mute e t) (fun m => eval rigid (d m) t) := by
  induction t with
  | var j => exact h j
  | @con _ a l => exact fixed a (fun _ _ => .con l) (fun _ => ⟨_,fun _ => rfl⟩)
  | app _ _ l r =>
    have w := l e d h
    rw [Tracks] at w
    exact w _ _ (r e d h)
  | lam t ih =>
    intro u v z
    apply ih (extend u e) (fun m => extend (v m) (d m))
    intro _ j
    cases j with
    | vz => exact z
    | vs j => exact h j

theorem linked (p : Trial Γ) (k : Key i Γ a) :
    Tracks a (read p k) (fun m => effect p m k) := by
  cases k with
  | ordinary j =>
    apply track (p.give j) silent (fun _ => reflectVars)
    intro b x
    exact fixed b (fun _ _ => .var x.level) (fun _ => ⟨_,fun _ => rfl⟩)
  | tag j =>
    intro u v h
    obtain ⟨r,q,z⟩ := h
    exact ⟨r,fun m => congrArg (m j) (q m),z⟩

theorem word (p : Trial Γ) (t : Marked Γ i) : Prints (visits p t) (printed p t) :=
  track t.body _ (fun m {_} x => effect p m (t.key x)) (fun j => linked p (t.key j))

end Matching.TraceCut
