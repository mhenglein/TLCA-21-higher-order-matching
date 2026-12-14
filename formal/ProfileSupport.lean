import ProfileBasis

/-! Observe a whole family of simultaneous deletions. Each selected
success in the original run has one finite support. Every run keeping
it succeeds. Supports of applications combine by addition. -/
namespace Matching.Profile

open CallCode
open Visibility (heads)

abbrev Mask := Nat → Bool
abbrev full : Mask := fun _ => true
abbrev Keeps (m : Mask) (xs : List Nat) := ∀ j ∈ xs, m j = true
abbrev Family (F : Frame) (a : Ty) := Mask → F.Value a

def Supported (D : Closed) (i : Nat) (s : Mask → Frame.PartialCode) :=
  ∀ n c, D.test i n c → s full n = some c →
    ∃ L : List Nat, L.length ≤ heads c ∧ ∀ m, Keeps m L → s m n = some c

def Safe (D : Closed) (F : Frame) : (a : Ty) → Family F a → Prop
  | .atom i, v => Supported D i (fun m => F.read (v m))
  | .arr a b, f => ∀ v : Family F a, (∀ m, Real F a (v m)) →
        Safe D F a v → Safe D F b (fun m => f m (v m))

variable {D : Closed} {F : Frame} {i : Nat} {a : Ty}

theorem constant (D : Closed) (i : Nat) (s : Frame.PartialCode) :
    Supported D i (fun _ => s) :=
  fun _ _ _ e => ⟨[],Nat.zero_le _,fun _ _ => e⟩

theorem together {s u : Mask → Frame.PartialCode}
    (p : Supported D i s) (q : Supported D a.result u) :
    Supported D i (fun m n => Frame.combine a (s m n) (u m n)) := by
  intro n c w e
  dsimp only at e
  cases b : s full n with
  | none => rw [b] at e; cases e
  | some f =>
    cases r : u full n with
    | none => rw [b,r] at e; cases e
    | some x =>
      rw [b,r] at e
      cases e
      obtain ⟨L,t,h⟩ := p _ _ (D.parts w).1 b
      obtain ⟨M,v,j⟩ := q _ _ (D.parts w).2 r
      refine ⟨L ++ M,by rw [List.length_append,heads]; exact Nat.add_le_add t v,?_⟩
      intro m hm
      dsimp only
      rw [h _ (fun _ a => hm _ (List.mem_append_left _ a)),
        j _ (fun _ a => hm _ (List.mem_append_right _ a))]
      rfl

theorem support_view (D : Closed) (F : Frame) (a : Ty) :
    (∀ v : Family F a, Safe D F a v →
      Supported D a.result (fun m => (F.view a).down (v m))) ∧
    (∀ s, Supported D a.result s → Safe D F a (fun m => (F.view a).up (s m))) := by
  induction a with
  | atom i =>
    constructor
    · exact fun _ h => h
    · intro s p n c dc eq
      obtain ⟨l,q,g⟩ := (F.clipped _ _ _).mp eq
      obtain ⟨L,w,h⟩ := p _ _ dc q
      exact ⟨L,w,fun m z => (F.clipped _ _ _).mpr ⟨l,h m z,g⟩⟩
  | arr a b ha hb =>
    constructor
    · intro f p n c dc e
      have z := ha.2 _ (constant D _ (fun _ => some (.var n)))
      have h := hb.1 _ (p _ (fun _ => .symbol _ _) z) (n+1)
      simp only [Frame.view] at e ⊢
      obtain ⟨u,t,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨L,w,q⟩ := h _ (D.body dc) t
      exact ⟨L,w,fun m v => Option.map_eq_some_iff.mpr ⟨u,q m v,rfl⟩⟩
    · intro s p x _ q
      exact hb.2 _ (together (a := a) p (ha.1 _ q))

theorem safe_tag (D : Closed) (F : Frame) (a : Ty) (p : Option Code) :
    Safe D F a (fun _ => tag F a p) := (support_view D F a).2 _ (constant _ _ _)

abbrev Envs (F : Frame) (Γ : Ctx) := Mask → Assignment F.Base Γ

theorem safe_eval {Γ : Ctx} (t : Tm Γ a) (s : Mask → Stamp) (e : Envs F Γ)
    (p : ∀ b j, Safe D F b (fun m => headsOf F (s m) b j)) (r : ∀ m, In F (e m))
    (h : ∀ {b} (j : Var Γ b), Safe D F b (fun m => e m j)) :
    Safe D F a (fun m => eval (headsOf F (s m)) (e m) t) := by
  induction t with
  | var j => exact h j
  | con i => exact p _ i
  | app f x ihf ihx =>
    have z := ihf e r h
    rw [Safe] at z
    exact z _ (fun m => .term _ _ _ (r m)) (ihx e r h)
  | lam t ih =>
    intro v hv q
    apply ih (fun m => extend (v m) (e m)) (fun m => cons (r m) (hv m))
    intro _ j
    cases j with
    | vz => exact q
    | vs i => exact h i

end Matching.Profile
