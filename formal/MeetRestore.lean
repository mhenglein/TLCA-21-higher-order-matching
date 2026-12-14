import MeetBind

/-! Simultaneous restoration after regrouping labels. A coordinate
has a type and a decoder at each new label. Repeated decoders may
be merged by profiles, even if they were distinct at old labels. -/
namespace Matching.Meet

variable {I J S L : Type} {F : Frame} {K : Sig} {Γ : Ctx} {a b : Ty}
  {e : L → (I → S) → Assignment F.Base Γ}

abbrev Kind (F : Frame) (L S : Type) := Σ b : Ty, L → S → F.Value b

def UsesAt (e : L → (I → S) → Assignment F.Base Γ) (kind : I → Kind F L S)
    (v : Var Γ b) (i : I) :=
  ∃ X : L → S → F.Value b, kind i = ⟨b,X⟩ ∧ ReadsAt e X v i

def Active (e : L → (I → S) → Assignment F.Base Γ) (kind : I → Kind F L S) (i : I) :=
  ∃ b, ∃ v : Var Γ b, UsesAt e kind v i

def Decoded (e : L → (I → S) → Assignment F.Base Γ) (kind : I → Kind F L S) :=
  ∀ {b} (v : Var Γ b), (∀ g t u, e g t v = e g u v) ∨ ∃ i, UsesAt e kind v i

theorem recover_one {kind : I → Kind F L S} (p : Decoded e kind) {f : I → I}
    (c : ∀ i, kind (f i) = kind i) (d : ∀ i, Active e kind i → Active e kind (f i))
    (v : Var Γ b) :
    ∃ u : Var Γ b, ∀ g t, e g (fun i => t (f i)) v = e g t u := by
  rcases p v with a|⟨i,m⟩
  · exact ⟨v,fun _ _ => a _ _ _⟩
  · obtain ⟨a,u,Y,h,y⟩ := d i ⟨_,v,m⟩
    obtain ⟨X,k,x⟩ := m
    have eq := h.symm.trans ((c i).trans k)
    cases eq
    exact ⟨u,fun g t => (x g _).trans (y g t).symm⟩

def Bounded (f : I → I) (kind : I → Kind F L S) (n : Nat) :=
  (∀ i, f (f i) = f i) ∧ (∀ i, kind (f i) = kind i) ∧
    ∀ b (l : List I), l.Nodup → (∀ i ∈ l, kind i = b ∧ f i = i) → l.length ≤ n

theorem restore {kind : I → Kind F L S} (p : Decoded e kind)
    (T : Table I) (W : Table J) (A : Table S)
    (P : J → (I → S) → Prop) (hp : ∀ j, Box (P j)) (label : J → L)
    (need : J → F.Value a → Prop)
    (r : ∀ f, Bounded f kind (flags W A).rows.length →
      ∃ t : Tm Γ a, Uses K t ∧ ∀ j (x : I → S), P j (fun i => x (f i)) →
        need j (eval F.interp (e (label j) (fun i => x (f i))) t)) :
    ∃ t : Tm Γ a, Uses K t ∧ ∀ j x, P j x →
      need j (eval F.interp (e (label j) x) t) := by
  obtain ⟨f,m,c,d,u,b⟩ := collapse P hp T W A kind (Active e kind)
  obtain ⟨t,w,g⟩ := r f ⟨m,c,b⟩
  let τ : Ren Γ Γ := fun v => Classical.choose (recover_one p c d v)
  refine ⟨ren τ t,Samples.rename_uses t w τ,?_⟩
  intro j x h
  have eq : (fun {_} v => e (label j) x (τ v) : Assignment F.Base Γ) =
      (e (label j) (fun i => x (f i)) : Assignment F.Base Γ) := by
    funext _ v
    exact (Classical.choose_spec (recover_one p c d v) _ _).symm
  rw [eval_ren,eq]
  exact g j x (u j x h)

end Matching.Meet
