import Visibility

/-! In the clipped target model a ground observation can depend on at most
as many independent ground inputs as it has heads. A successful observation
gives a support valid for all inputs, even inputs on which readback fails. -/
namespace Matching.Ground

open Visibility

abbrev Tape (F : Frame) := Nat → F.Base 0
abbrev Family (F : Frame) (a : Ty) := Tape F → F.Value a
abbrev Forest (F : Frame) := Tape F → Frame.PartialCode

variable {F : Frame} {a b : Ty} {Γ : Ctx}

def Same (S : List Nat) (x y : Tape F) := ∀ i ∈ S, x i = y i

def Limited (s : Forest F) := ∀ n x c, s x n = some c →
  ∃ S : List Nat, S.length ≤ heads c ∧ ∀ v w : Tape F, Same S v w → s v n = s w n

def Tame (F : Frame) : (a : Ty) → Family F a → Prop
  | .atom _, v => Limited (F := F) (fun x => F.read (v x))
  | .arr a b, f => ∀ v : Family F a, Tame F a v → Tame F b (fun x => f x (v x))

def Fixed (F : Frame) (a : Ty) (v : F.Value a) := Tame F a (fun _ => v)

theorem read_eq (v : F.Base 0) (n : Fin F.limit) :
    F.read v n.val = (v n).map Subtype.val := by simp [Frame.read,n.isLt]

theorem fixed_base {i : Nat} (v : F.Value (.atom i)) : Fixed F (.atom i) v := by
  intro n x c _
  exact ⟨[],Nat.zero_le _,fun _ _ _ => rfl⟩

theorem projection (i j : Nat) : Tame F (.atom i) (fun x => x j) := by
  intro n x c h
  have p : 1 ≤ heads c := by
    clear h
    induction c with
    | var | con => exact Nat.le_refl _
    | lam _ ih => exact ih
    | app _ _ _ ih _ => exact Nat.le_trans ih (Nat.le_add_right _ _)
  refine ⟨[j],p,?_⟩
  intro v w e
  dsimp only
  rw [e j List.mem_cons_self]

theorem limited_lam {s : Forest F} (h : Limited s) :
    Limited (F := F) (fun x n => (s x (n+1)).map Code.lam) := by
  intro n x c obs
  obtain ⟨d,e,rfl⟩ := Option.map_eq_some_iff.mp obs
  obtain ⟨S,m,r⟩ := h _ _ _ e
  exact ⟨S,m,fun v w g => congrArg (Option.map Code.lam) (r v w g)⟩

theorem limited_app {s u : Forest F} (h : Limited s) (k : Limited u) (a : Ty) :
    Limited (F := F) (fun x n => Frame.combine a (s x n) (u x n)) := by
  intro n x c obs
  dsimp only at obs
  cases e : s x n with
  | none => rw [e] at obs; cases obs
  | some l =>
    cases f : u x n with
    | none => rw [e,f] at obs; cases obs
    | some d =>
      rw [e,f] at obs; cases obs
      obtain ⟨S,m,r⟩ := h _ _ _ e
      obtain ⟨T,j,q⟩ := k _ _ _ f
      refine ⟨S ++ T,by rw [List.length_append,heads]; exact Nat.add_le_add m j,?_⟩
      intro v w g
      dsimp only
      rw [r v w (fun i t => g i (List.mem_append_left _ t)),
          q v w (fun i t => g i (List.mem_append_right _ t))]

theorem limited_clip {s : Forest F} (h : Limited s) :
    Limited (F := F) (fun x => F.read (F.clip (s x))) := by
  intro n x c m
  obtain ⟨S,d,p⟩ := h n x c ((F.clipped _ _ _).mp m).2.1
  refine ⟨S,d,?_⟩
  intro v w g
  have eq := p v w g
  simp only [Frame.read,Frame.clip,eq]

theorem limited_const (s : Frame.PartialCode) : Limited (F := F) (fun _ => s) :=
  fun _ _ _ _ => ⟨[],Nat.zero_le _,fun _ _ _ => rfl⟩

theorem tame_view (F : Frame) (a : Ty) :
    (∀ v : Family F a, Tame F a v →
      Limited (F := F) (fun x => (F.view a).down (v x))) ∧
    (∀ s : Forest F, Limited s → Tame F a (fun x => (F.view a).up (s x))) := by
  induction a with
  | atom _ => exact ⟨fun _ h => h,fun _ h => limited_clip h⟩
  | arr a b ha hb =>
    constructor
    · intro f hf n
      rw [Tame] at hf
      have t := ha.2 _ (limited_const (F := F) (fun _ => some (.var n)))
      exact limited_lam (hb.1 _ (hf _ t)) n
    · intro s hs
      rw [Tame]
      exact fun v hv => hb.2 _ (limited_app hs (ha.1 _ hv) a)

theorem fixed_up (F : Frame) (a : Ty) (s : Frame.PartialCode) :
    Fixed F a ((F.view a).up s) := (tame_view F a).2 _ (limited_const s)

theorem tame_term (F : Frame) (t : Tm Γ a) (e : Tape F → Assignment F.Base Γ)
    (h : ∀ {b} (i : Var Γ b), Tame F b (fun x => e x i)) :
    Tame F a (fun x => eval F.interp (e x) t) := by
  induction t with
  | var i => exact h i
  | con i => exact fixed_up _ _ _
  | app f t ihf iht =>
    have z := ihf e h
    rw [Tame] at z
    exact z _ (iht e h)
  | lam t ih =>
    rw [Tame]
    intro v q
    apply ih (fun x => extend (v x) (e x))
    intro b i
    cases i with
    | vz => exact q
    | vs j => exact h j

theorem fixed_term (F : Frame) (t : Tm Γ a) (e : Assignment F.Base Γ)
    (h : ∀ {b} (i : Var Γ b), Fixed F b (e i)) :
    Fixed F a (eval F.interp e t) := tame_term F t (fun _ => e) h

end Matching.Ground
