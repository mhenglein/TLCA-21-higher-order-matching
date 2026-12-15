import BlockEscape

/-! Group demands by the selected higher inputs. All ground
arguments, passive variables and terminal slots are free to vary. -/
namespace Matching.Block

open Rows CallDemand CallSource

variable {F : Frame} {K : Sig} {U Γ : Ctx} {a b A : Ty}
  {n m p d : Nat} {h : 2 ≤ d} {S : Space F K h U m p n}
  {e : Env F n Γ} {v : Fin n → F.Value a} {R : List (Entry F m)}

def signatureOf (F : Frame) : (a : Ty) → Query F a → Query F a
  | .atom _, _ => (0 : Nat)
  | .arr (.atom i) b, q => (F.interp (.atom i) 0, signatureOf F b q.2)
  | .arr (.arr _ _) b, q => (q.1,signatureOf F b q.2)

theorem canonical (F : Frame) (a : Ty) (q : Query F a) :
    signatureOf F a (signatureOf F a q) = signatureOf F a q := by
  induction a with
  | atom => rfl
  | arr a b _ ih => cases a <;> simp only [signatureOf,ih] <;> rfl

theorem packet (K : Sig) (h : 2 ≤ d) (t : ∀ {b}, Domain b a → Deep A b)
    (q : Fin m → Query F a) :
    ∃ r, Pick F K h A ([] : List (Entry F m)) a r ∧ ∀ g z,
      Valid F K h a z → signatureOf F a z = signatureOf F a (q g) → r g z := by
  classical
  induction a with
  | atom => exact ⟨_,.base,fun _ _ _ _ => trivial⟩
  | arr a b _ ih =>
    obtain ⟨r,pr,u⟩ := ih (fun w => t (.later w)) (fun i => (q i).2)
    cases a with
    | atom i =>
      refine ⟨_,.free pr,?_⟩
      intro g z h' w
      exact ⟨passive_atom h'.1,u g _ h'.2 (congrArg Prod.snd w)⟩
    | arr c y =>
      let x := fun g => if Inside F K h (c ⇒ y) (q g).1 then (q g).1 else
        (F.view (c ⇒ y)).up (fun _ => some (.var 0))
      have z : Admissible F K h A [] (c ⇒ y) x := by
        refine ⟨⟨_,_,rfl⟩,deep_active (t .first),?_,.inl (t .first)⟩
        intro g
        unfold x
        split
        · assumption
        · exact probe _ _ _ _ _
      refine ⟨_,.given z pr,?_⟩
      intro g q' good eq
      have k : q'.1 = (q g).1 := (Prod.mk.inj eq).1
      have w : Inside F K h (c ⇒ y) (q g).1 := k ▸ good.1
      exact ⟨k.trans (ite_eq_left w).symm,u g _ good.2 (congrArg Prod.snd eq)⟩

def SameRow (e : Env F n Γ) (i j : Fin n) := ∀ {a} (x : Var Γ a), e i x = e j x

theorem copy {i j : Fin n} (ctx : Model F K h e) (l : n ≤ d)
    (r : Admits F K e a v none) (eq : SameRow e i j) :
    Below F K h a (v i) (v j) := by
  apply compare_rows (w := grid F l e) (q := true) (v := v) (r d l) i j
  rintro b _ ⟨x,rfl⟩
  change Below F K h b (e i x) (e j x)
  rw [eq x]
  exact reflexive (ctx j x)

theorem see_copy {i j : Fin n} (ctx : Model F K h e) (l : n ≤ d)
    (r : Admits F K e a v none) (eq : SameRow e i j)
    (u : Tm Γ a) (q : Query F a) (valid : Valid F K h a q)
    (ok : Keeps F a (v j) (valuesAt F e u j) q) :
    Keeps F a (v i) (valuesAt F e u i) q := by
  have z : valuesAt F e u i = valuesAt F e u j := by
    apply congrArg (fun w : Assignment F.Base Γ => eval F.interp w u)
    funext _ x
    exact eq x
  rw [z]
  exact fun c p => ok c (keep (copy ctx l r eq) valid c p)

theorem restore (ctx : Context S A R e) (ρ : Fin m → Fin m)
    (i : Fin n) (g : Fin m) (z : ρ g = S.label i) :
    ∃ j, S.label j = g ∧ SameRow e i (select S ρ j) := by
  obtain ⟨j,r,w⟩ := S.move i g
  refine ⟨j,r,?_⟩
  intro a x
  obtain ⟨k,y⟩ := selected S ρ j
  rcases ctx.2 x with ⟨l,t⟩ | ⟨f,_,t⟩
  · rw [t i,t _,y,w]
  · rw [t i,t _,k,r,z]

def Collects (S : Space F K h U m p n) (e : Env F n Γ) (a : Ty)
    (v : Fin n → F.Value a) (L : List (Fin m × Query F a)) :=
  ∃ t : Tm Γ a, Uses K t ∧ ∀ i q, Valid F K h a q →
    (S.label i,signatureOf F a q) ∈ L → Keeps F a (v i) (valuesAt F e t i) q

theorem small_lists (ctx : Context S A R e) (l : n ≤ d) (crit : Critical A a)
    (r : Admits F K e a v none) (z : AllSmall S A e a v)
    (L : List (Fin m × Query F a)) (len : L.length ≤ m) : Collects S e a v L := by
  cases m with
  | zero => exact ⟨_,allowed_spare _ _ _,fun i => Fin.elim0 (S.label i)⟩
  | succ m =>
    let b := fun i : Fin (m+1) => if p : i.val < L.length then L.get ⟨i.val,p⟩
      else ((0 : Fin (m+1)),start F a 0)
    have mem (x) (g : x ∈ L) : ∃ i, b i = x := by
      obtain ⟨j,eq⟩ := List.mem_iff_get.mp g
      exact ⟨⟨j.val,Nat.lt_of_lt_of_le j.isLt len⟩,by simpa only [b,dite_eq_left j.isLt] using eq⟩
    let ρ := fun i => (b i).1
    obtain ⟨u,p,w⟩ := packet K h (A := A) (fun t => ⟨_,crit,t⟩) (fun i => (b i).2)
    obtain ⟨t,ut,yes⟩ := z ρ u p
    refine ⟨t,ut,?_⟩
    intro i q valid included
    obtain ⟨g,eg⟩ := mem _ included
    obtain ⟨j,ej,equal⟩ := restore ctx ρ i g (by simp [ρ,eg])
    apply see_copy (local_model ctx) l r equal t q valid
    apply yes j q valid
    rw [ej]
    apply w g q valid
    rw [eg]
    exact (canonical F a q).symm

end Matching.Block
