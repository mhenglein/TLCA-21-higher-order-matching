import OrderWordForced
import Tables

/-! A finite Boolean model bounds the number of independent unary
variables recoverable through any context, with ground variables free. -/
namespace Matching.OrderWord

variable {a : Ty} {Γ Δ : Ctx}

def zeros : Constants Two := fun a _ => reset false a

def Low : (a : Ty) → Val Two a → Prop
  | .atom _, b => b = false
  | .arr c d, f => ∀ x, Low c x → Low d (f x)

def Good (e : Assignment Two Γ) := ∀ {a} (i : Var Γ a), Low a (e i)

theorem base (a : Ty) : Low a (reset false a) := by
  induction a with
  | atom _ => rfl
  | arr _ _ _ ih => exact fun _ _ => ih

theorem low (t : Tm Γ a) {e : Assignment Two Γ} (p : Good e) :
    Low a (eval zeros e t) := by
  induction t with
  | var i => exact p i
  | con _ => exact base _
  | app _ _ l r => exact l p _ (r p)
  | lam _ ih =>
    intro x u
    apply ih
    intro c i
    cases i with
    | vz => exact u
    | vs j => exact p j

theorem grow (v : Val Two a) (p : Low a v)
    {l : List (Assignment Two Γ)} (u : l.Nodup) (g : ∀ e ∈ l, Good e) :
    (l.map (@extend Γ a Two v)).Nodup ∧
    ∀ e ∈ l.map (@extend Γ a Two v), Good e := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ u
    intro x y n eq
    apply n
    funext b i
    exact congrArg (fun e : Assignment Two (a :: Γ) => e (.vs i)) eq
  · intro e m
    obtain ⟨x,r,rfl⟩ := List.mem_map.mp m
    intro b j
    cases j with
    | vz => exact p
    | vs i => exact g x r i

theorem many (h : Unary Γ) :
    ∃ l : List (Assignment Two Γ), l.length = 2^Γ.length ∧ l.Nodup ∧ ∀ e ∈ l, Good e := by
  induction Γ with
  | nil =>
    exact ⟨[@nilEnv Two],rfl,by simp,fun _ _ _ i => nomatch i⟩
  | cons a Γ ih =>
    cases h .vz
    obtain ⟨l,u,n,g⟩ := ih (fun i => h (.vs i))
    let k : Val Two D := fun _ => false
    let j : Val Two D := fun z => z
    obtain ⟨a,b⟩ := grow k (fun _ _ => rfl) n g
    obtain ⟨c,d⟩ := grow j (fun _ p => p) n g
    refine ⟨_,?_,List.nodup_append.mpr ⟨a,c,?_⟩,?_⟩
    · rw [List.length_append,List.length_map,List.length_map,u,List.length_cons,Nat.pow_succ]
      omega
    · intro x e y f eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp f
      exact Bool.false_ne_true (congrArg (fun q : Assignment Two (D :: Γ) => q .vz true) eq)
    · intro e r
      rcases List.mem_append.mp r with z | z
      · exact b e z
      · exact d e z

def full : (a : Ty) → Table (Val Two a)
  | .atom _ => Table.ofList (X := Bool) [false,true] (by intro b; cases b <;> simp)
  | .arr c d => Table.fn (full c) (full d) (reset false d)

def possible : (a : Ty) → List (Val Two a)
  | .atom _ => [false]
  | .arr (.atom _) (.atom _) => [fun _ => false,fun z => z]
  | t => (full t).rows

theorem member (a : Ty) {v : Val Two a} (p : Low a v) : v ∈ possible a := by
  cases a with
  | atom _ => exact List.mem_singleton.mpr p
  | arr c d =>
    cases c with
    | arr _ _ => exact Table.covers _ _
    | atom i =>
      cases d with
      | arr _ _ => exact Table.covers _ _
      | atom j =>
        have f : v false = false := p _ rfl
        cases t : v true with
        | false =>
          exact List.mem_cons.mpr (.inl (by funext x; cases x; exact f; exact t))
        | true =>
          exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (by
            funext x; cases x; exact f; exact t)))

def envs : (Γ : Ctx) → List (Assignment Two Γ)
  | [] => [@nilEnv Two]
  | a :: Γ => (possible a).flatMap (fun v => (envs Γ).map (@extend Γ a Two v))

def capacity : Ctx → Nat
  | [] => 1
  | a :: Γ => (possible a).length * capacity Γ

theorem count_envs (Γ : Ctx) : (envs Γ).length = capacity Γ := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    simp only [envs,capacity,List.length_flatMap,List.length_map,ih,List.map_const',
      List.sum_replicate_nat]

theorem covers {e : Assignment Two Γ} (p : Good e) : @e ∈ envs Γ := by
  induction Γ with
  | nil =>
    apply List.mem_singleton.mpr
    funext b j
    cases j
  | cons a Γ ih =>
    let f : Assignment Two Γ := fun i => e (.vs i)
    refine List.mem_flatMap.mpr ⟨e .vz,member _ (p .vz),List.mem_map.mpr ⟨@f,?_,?_⟩⟩
    · exact ih (fun j => p (.vs j))
    · funext b i
      cases i <;> rfl

end Matching.OrderWord
