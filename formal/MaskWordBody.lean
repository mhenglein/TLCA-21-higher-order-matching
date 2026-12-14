import MaskWordStrip

/-! Four guards distinguish the forced ends of three kinds of body. -/
namespace Matching.MaskWord

open Rows CallSource

variable {n m k d : Nat} {s : Sample n d} {fit : d ≤ k}

structure Guards (s : Sample n d) where
  c : Fin d
  f : Fin d
  e : Fin d
  p : Fin d
  rc : s.r c = .clean
  rf : s.r f = .start
  re : s.r e = .last
  rp : s.r p = .plus
  xc : s.x c = fun _ => id
  xf : s.x f = fun _ => id
  xe : s.x e = fun _ => id
  xp : s.x p = fun _ => id
  zc : s.z c = a
  zf : s.z f = a
  ze : s.z e = a

def Locks (g : Guards s) (b h : B) (v : Fin d → B) :=
  v g.c = a ∧ v g.f = b ∧ v g.e = h ∧ v g.p = goal

variable {g : Guards s} {b h : B} {y v : Fin d → B}

theorem remove {l : Tape n} (u : Locks g b h v) (eq : ∀ i, v i = play (s.x i) l (y i)) :
    Locks g b h y := by
  simpa only [Locks,eq,g.xc,g.xf,g.xe,g.xp,neutral] using u

theorem forced (u : Locks g b h y) {q : Fin d → B} (t : Tail s m fit q y) :
    (∃ (x : Fin d → Vec m) (z : Fin d → B),
      (∀ j, Gives (layer s m fit q) D (fun i => x i j)) ∧ Gives (layer s m fit q) O z ∧
      y = fun i => run (s.r i) (x i) (List.finRange m) (z i)) ∨ y = s.z ∨ y = q := by
  cases t with
  | left Y =>
    have e := u.1
    simp only [g.rc] at e
    exact (no_mark _ e).elim
  | right x z hx hz => exact .inl ⟨x,z,hx,hz,rfl⟩
  | outer => exact .inr (.inl rfl)
  | inner => exact .inr (.inr rfl)
  | leaf => exact (ag u.2.2.2).elim
  | fail => exact (ba u.1).elim
  | mark _ => exact (no_mark _ u.1).elim

theorem transmit (u : Locks g a h y) {q : Fin d → B} (t : Tail s m fit q y) :
    y = s.z ∨ y = q := by
  rcases forced u t with ⟨x,z,_,_,rfl⟩ | e
  · have e := u.2.1
    simp only [g.rf] at e
    exact (no_mark _ e).elim
  · exact e

abbrev Body (s : Sample n d) (m : Nat) (fit : d ≤ k) := layer s m fit s.z

theorem enter (r : Gives (Body s m fit) O v) (u : Locks g goal goal v) :
    ∃ (l : Tape n) (x : Fin d → Vec m) (z : Fin d → B),
      (∀ j, Gives (Body s m fit) D (fun i => x i j)) ∧ Gives (Body s m fit) O z ∧
      (∀ i, v i = play (s.x i) l (run (s.r i) (x i) (List.finRange m) (z i))) ∧
      Locks g a goal (fun i => play (x i) (List.finRange m) (after (s.r i) (z i))) := by
  obtain ⟨l,y,t,e⟩ := strip r
  have h := remove u e
  rcases forced h t with ⟨x,z,hx,hz,rfl⟩ | rfl | rfl
  · refine ⟨l,x,z,hx,hz,e,?_⟩
    simp only [Locks,run,g.rc,g.rf,g.re,g.rp] at h ⊢
    exact ⟨h.1,(mark _).mp h.2.1,h.2.2⟩
  · exact (ag (g.zf.symm.trans h.2.1)).elim
  · exact (ag (g.zf.symm.trans h.2.1)).elim

theorem exit_word (r : Gives (Body s m fit) O v) (u : Locks g a a v) :
    ∃ l : Tape n, ∀ i, v i = play (s.x i) l (s.z i) := by
  obtain ⟨l,y,t,e⟩ := strip r
  rcases transmit (remove u e) t with rfl | rfl <;> exact ⟨l,e⟩

theorem callback {f : Fin d → U} {q : Fin d → B}
    (p : Gives (Body s m fit) D f) (u : Locks g a goal (fun i => f i (q i))) :
    Locks g a goal q ∧ ∃ l : Tape n, ∀ i, f i (q i) = play (s.x i) l (q i) := by
  have r : Maps (Body s m fit) (layer s m fit q) id := by
    intro c y t
    cases t with
    | left => exact Local.left
    | right => exact Local.right
    | arg j => exact Local.arg j
    | outer | inner => exact Local.outer
  have z : Gives (layer s m fit q) O q := given_long Local.inner
  obtain ⟨l,y,t,e⟩ := strip (application (a := O) (c := O) (reindex (z := layer s m fit q) p id @r) z)
  have h := remove u e
  rcases transmit h t with rfl | rfl
  · exact (ag (g.ze.symm.trans h.2.2.1)).elim
  · exact ⟨h,l,e⟩

end Matching.MaskWord
