import RootPart

/-! A common success set, a distinguished failure row, and two kinds
of three-row experiments. Both copies use one ordered pair of rows. -/
namespace Matching.Fork

open Rows CallDemand RootBit

structure Test (F : Frame) (K : Sig) {d : Nat} (h : 2 ≤ d) (G : Goal) where
  fit : 3 ≤ d
  w : World F.Base d
  closed : ∀ {a x}, w.given a x → ∀ i, Inside F K h a (x i)
  rich : ∀ {a x}, Inside F K h a x → w.given a (fun _ => x)
  neg : Fin w.n
  seed : Fin w.n
  keep : Fin w.n → Prop
  mem : keep seed

variable {F : Frame} {K : Sig} {d : Nat} {h : 2 ≤ d} {G : Goal}
  {a b : Ty} {t : Test F K h G}

def Accept (t : Test F K h G) (P : Fin t.w.n → Prop) :=
  (∀ i, t.keep i → P i) → P t.neg

def Avail (t : Test F K h G) (a : Ty) (x : Fin t.w.n → F.Value a) :=
  Der K F.interp d t.w a x true

theorem point {x : Fin t.w.n → F.Value a} (e : Avail t a x) (i : Fin t.w.n) :
    Inside F K h a (x i) := at_row e i (fun g => t.closed g i)

theorem fixed (t : Test F K h G) {x : F.Value a} (e : Inside F K h a x) :
    Avail t a (fun _ => x) :=
  (reflect_reify K F.interp d a).2 _ _ ((reflect_reify K F.interp d a).1 _ _ (.var (t.rich e)))

def triple {α : Type} (x y z : α) (j : Fin 3) := if j = 0 then x else if j = 1 then y else z

def mix (t : Test F K h G) (l r : Fin 3 → Fin t.w.n) : World F.Base d :=
  ⟨3,t.fit,fun a y => ∃ x, t.w.given a x ∧
    (y = (fun j => x (l j)) ∨ y = (fun j => x (r j)))⟩

def Check (t : Test F K h G) (l r : Fin 3 → Fin t.w.n) :=
  ∀ z : Fin 3 → F.Value G.out, Der K F.interp d (mix t l r) G.out z true →
    Hit F G (z 1) → Hit F G (z 2) → Hit F G (z 0)

def NoFork (t : Test F K h G) :=
  Check t (triple t.neg t.seed t.neg) (triple t.neg t.neg t.seed) ∧
  ∀ i, t.keep i →
    Check t (triple i t.seed i) (triple t.seed t.seed i) ∧
    Check t (triple t.seed i t.seed) (triple i i t.seed)

theorem corner {l r : Fin 3 → Fin t.w.n} (k : Check t l r)
    {f : Fin t.w.n → F.Value (a ⇒ b)} {x : Fin t.w.n → F.Value a}
    {H : F.Value (b ⇒ G.out)} (p : Avail t (a ⇒ b) f) (q : Avail t a x)
    (u : Inside F K h (b ⇒ G.out) H) :
    Hit F G (H (f (l 1) (x (r 1)))) → Hit F G (H (f (l 2) (x (r 2)))) →
      Hit F G (H (f (l 0) (x (r 0)))) := by
  have L : Maps t.w (mix t l r) l := fun {_ x} g => ⟨x,g,.inl rfl⟩
  have R : Maps t.w (mix t l r) r := fun {_ x} g => ⟨x,g,.inr rfl⟩
  exact k _ (application (reindex (fixed t u) l L)
    (application (reindex p l L) (reindex q r R)))

theorem diagonal (k : NoFork t)
    {f : Fin t.w.n → F.Value (a ⇒ b)} {x : Fin t.w.n → F.Value a}
    {H : F.Value (b ⇒ G.out)} (p : Avail t (a ⇒ b) f) (q : Avail t a x)
    (u : Inside F K h (b ⇒ G.out) H)
    (L : Accept t (fun i => Hit F G (H (f i (x t.seed)))))
    (R : Accept t (fun i => Hit F G (H (f t.seed (x i))))) :
    Accept t (fun i => Hit F G (H (f i (x i)))) := by
  intro good
  have ok := good t.seed t.mem
  exact corner k.1 p q u
    (R (fun i m => corner (k.2 i m).2 p q u (good i m) ok))
    (L (fun i m => corner (k.2 i m).1 p q u ok (good i m)))

end Matching.Fork
