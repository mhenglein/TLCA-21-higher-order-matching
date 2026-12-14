import GroupResidual

/-! Record the actual argument supplying a ground head. A path may
only apply this one column to jointly derivable long arguments. -/
namespace Matching.Routes

open Rows CallDemand CallCode CallHead

inductive Path (F : Frame) (K : Sig) {d : Nat} (w : World F.Base d)
    (b : Ty) (v : Fin w.n → F.Value b) : (t : Ty) → (Fin w.n → F.Value t) → Prop
  | start : Path F K w b v b v
  | app {s t : Ty} {g : Fin w.n → F.Value (s ⇒ t)} {x : Fin w.n → F.Value s}
      (p : Path F K w b v (s ⇒ t) g) (z : Der K F.interp d w s x true) :
      Path F K w b v t (fun i => g i (x i))

variable {F : Frame} {K : Sig} {d n m : Nat} {h : 2 ≤ d} {l : n ≤ d}
  {a b t : Ty} {q : Fin n → Query F a}

theorem Path.restrict {w z : World F.Base d} {r : Fin z.n → Fin w.n}
    {v : Fin w.n → F.Value b} {u : Fin w.n → F.Value t}
    (p : Path F K w b v t u) (g : Maps w z r) :
    Path F K z b (fun i => v (r i)) t (fun i => u (r i)) := by
  induction p with
  | start => exact .start
  | app _ y ih => exact .app ih (reindex y r g)

theorem Path.answer {w : World F.Base d} {v : Fin w.n → F.Value b} {u : Fin w.n → F.Value t}
    (p : Path F K w b v t u) (i : Fin w.n) (z : Query F t) :
    ∃ y : Query F b, slot F b y = slot F t z ∧
      ground F b (v i) y = ground F t (u i) z := by
  induction p with
  | start => exact ⟨_,rfl,rfl⟩
  | @app s t g x _ _ ih => exact ih (x i,z)

theorem Path.tail {w : World F.Base d} {v : Fin w.n → F.Value b} {u : Fin w.n → F.Value t}
    (p : Path F K w b v t u) (i : Fin w.n) (z : Query F t)
    (clean : ∀ {s x}, w.given s x → Inside F K h s (x i)) (g : Valid F K h t z) :
    ∃ y : Query F b, slot F b y = slot F t z ∧
      ground F b (v i) y = ground F t (u i) z ∧ Valid F K h b y := by
  induction p with
  | start => exact ⟨_,rfl,rfl,g⟩
  | @app s t f x _ w ih => exact ih (x i,z) ⟨at_row w i clean,g⟩

theorem from_spine {v : Fin n → F.Value t} (s : CallHead.Spine F K l a q t v) :
    ∃ b, ∃ k : Pick b a, b.result = t.result ∧
      Path F K (opened F l a q) b (fun i => get F k (q i)) t v := by
  induction s with
  | head k => exact ⟨_,k,rfl,.start⟩
  | app _ x ih =>
    obtain ⟨b,k,r,p⟩ := ih
    exact ⟨b,k,r,.app p x⟩

theorem shrink {l' : m ≤ d} (r : Fin m → Fin n) :
    Maps (opened F l a q) (opened F l' a (fun i => q (r i))) r := by
  rintro _ _ (⟨j,rfl⟩ | ⟨z,rfl⟩)
  · exact .inl ⟨j,rfl⟩
  · exact .inr ⟨z,rfl⟩

theorem constant_ground (x : Base F) (z : Query F a) :
    ground F a (constant F x a) z = x := by
  induction a with
  | atom => rfl
  | arr _ _ _ ih => exact ih _

def At (F : Frame) (K : Sig) (l : n ≤ d) (a : Ty) (q : Fin n → Query F a)
    (f : F.Value a) (k : Pick b a) :=
  Path F K (opened F l a q) b (fun i => get F k (q i))
    (.atom a.result) (fun i => ground F a f (q i))

theorem At.fixed {k : Pick b a} {f : F.Value a}
    (p : At F K l a q f k) (i : Fin n) {x : Base F}
    (e : get F k (q i) = constant F x b) : ground F a f (q i) = x := by
  obtain ⟨u,_,g⟩ := Path.answer p i (0 : Nat)
  rw [e,constant_ground] at g
  exact g.symm

end Matching.Routes
