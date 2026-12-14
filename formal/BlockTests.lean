import BlockContext

/-! A test fixes a higher input at each label or uses a passive
coordinate. All passive choices and slots must work simultaneously.
The test is applied only to valid queries. -/
namespace Matching.Block

open Rows CallDemand CallSource

variable {F : Frame} {K : Sig} {U Γ : Ctx} {a b A : Ty}
  {n m p d : Nat} {h : 2 ≤ d} {S : Space F K h U m p n}
  {e : Env F n Γ} {R : List (Entry F m)} {v : Fin n → F.Value a}

abbrev Tests (F : Frame) (m : Nat) (a : Ty) := Fin m → Query F a → Prop

inductive Pick (F : Frame) (K : Sig) (h : 2 ≤ d) (A : Ty) (R : List (Entry F m)) :
    (a : Ty) → Tests F m a → Prop
  | base {i : Nat} : Pick F K h A R (.atom i) (fun _ _ => True)
  | free {a b : Ty} {r : Tests F m b} (s : Pick F K h A R b r) :
      Pick F K h A R (a ⇒ b) (fun g q => Passive F K h a q.1 ∧ r g q.2)
  | given {a b : Ty} {r : Tests F m b} {x : Fin m → F.Value a}
      (z : Admissible F K h A R a x) (s : Pick F K h A R b r) :
      Pick F K h A R (a ⇒ b) (fun g q => q.1 = x g ∧ r g q.2)

def MeetsTest (S : Space F K h U m p n) (e : Env F n Γ)
    (a : Ty) (v : Fin n → F.Value a) (r : Tests F m a) :=
  ∃ t : Tm Γ a, Uses K t ∧
    ∀ i q, Valid F K h a q → r (S.label i) q → Keeps F a (v i) (valuesAt F e t i) q

def Answers (S : Space F K h U m p n) (A : Ty) (R : List (Entry F m)) (e : Env F n Γ)
    (a : Ty) (v : Fin n → F.Value a) :=
  ∀ r, Pick F K h A R a r → MeetsTest S e a v r

theorem passive_test (F : Frame) (K : Sig) (h : 2 ≤ d) (A : Ty) (R : List (Entry F m))
    (a : Ty) : ∃ r, Pick F K h A R a r ∧ ∀ g z, r g (start F a z) := by
  induction a with
  | atom => exact ⟨_,.base,fun _ _ => trivial⟩
  | arr a b _ ih =>
    obtain ⟨r,test,ok⟩ := ih
    exact ⟨_,.free (a := a) test,fun g z => ⟨passive_probe _ _ _ _ z,ok g (z+1)⟩⟩

theorem quote_all (z : Answers S A R e a v) :
    ∃ t : Tm Γ a, Uses K t ∧ ∀ i u,
      Positive.Extends ((F.view a).down (v i) u) ((F.view a).down (valuesAt F e t i) u) := by
  obtain ⟨r,w,ok⟩ := passive_test F K h A R a
  obtain ⟨t,u,g⟩ := z r w
  refine ⟨t,u,?_⟩
  intro i j c e'
  obtain ⟨good,f⟩ := CallDemand.initial K h (x := v i) (a := a) (F := F) e'
  exact f _ (g i _ good (ok _ _))

def Head (_S : Space F K h U m p n) (A : Ty) (e : Env F n Γ)
    (a : Ty) (v : Fin n → F.Value a) :=
  (CallSource.Spine A a ∧ Supported F K h e a v) ∨
    ∃ t : Tm Γ a, Uses K t ∧ ∃ s w : Forest n, ∀ i,
      v i = (F.view a).up (s i) ∧ valuesAt F e t i = (F.view a).up (w i) ∧
      ∀ j, Positive.Extends (s i j) (w i j)

theorem head_variable (f : Context S A R e) (x : Var Γ a) :
    Head S A e a (fun i => e i x) := by
  rcases f.2 x with ⟨j,w⟩ | ⟨u,z,_⟩
  · let s := fun i => code F a (S.get a j i)
    have eq (i) : e i x = (F.view a).up (s i) := (w i).trans (encoded (S.valid _ _ i))
    exact .inr ⟨.var x,trivial,s,s,fun i => ⟨eq i,eq i,fun _ _ e => e⟩⟩
  · exact .inl ⟨(fun r => ⟨_,z.2.1,r⟩),.var x,trivial,fun i =>
      reflexive (local_model f i x)⟩

theorem head_apply {f : Fin n → F.Value (a ⇒ b)} {x : Fin n → F.Value a}
    (r : Head S A e (a ⇒ b) f) (t : Answers S A R e a x)
    (u : Critical A a → Supported F K h e a x) :
    Head S A e b (fun i => f i (x i)) := by
  rcases r with ⟨z,w⟩ | ⟨v,hv,s,w,j⟩
  · exact .inl ⟨fun y => z (.later y),supported_app w (u (z .first))⟩
  obtain ⟨y,hy,m⟩ := quote_all t
  refine .inr ⟨.app v y,And.intro hv hy,
    fun i z => Frame.combine a (s i z) ((F.view a).down (x i) z),
    fun i z => Frame.combine a (w i z) ((F.view a).down (valuesAt F e y i) z),?_⟩
  intro i
  refine ⟨?_,?_,fun z => Positive.extends_app a ((j i).2.2 z) (m i z)⟩
  · exact congrArg (fun z : F.Value (a ⇒ b) => z (x i)) (j i).1
  · exact congrArg (fun z : F.Value (a ⇒ b) => z (valuesAt F e y i)) (j i).2.1

theorem base_answer {i : Nat} {v : Fin n → F.Value (.atom i)}
    (u : Head S A e (.atom i) v) : Answers S A R e (.atom i) v := by
  intro q _
  rcases u with ⟨_,t,m,w⟩ | ⟨t,m,s,z,w⟩
  · exact ⟨t,m,fun j r ok _ => keep (w j) ok⟩
  · refine ⟨t,m,?_⟩
    intro j r _ _ c f
    change F.read (v j) r = some c at f
    change F.read (valuesAt F e t j) r = some c
    rw [(w j).1] at f
    rw [(w j).2.1]
    obtain ⟨l,k,p⟩ := (F.clipped _ _ _).mp f
    exact (F.clipped _ _ _).mpr ⟨l,(w j).2.2 _ _ k,p⟩

end Matching.Block
