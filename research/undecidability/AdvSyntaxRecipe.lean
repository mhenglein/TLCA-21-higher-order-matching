import AdvSyntaxBox

/-! The same arithmetic expressions instantiate at typed syntax and
at the counter model. Here is the evaluation lemma between them. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}

abbrev StateTm (d : Nat) (Γ : Ctx) := Tm Γ (Box d)
abbrev RepliesTm (d : Nat) (Γ : Ctx) := Fin d × Fin d → Tm Γ A

def tokenTm (m : Mode (Fin d)) (i : Fin d) : StateTm d Γ :=
  guardTm (pack (fun _ x =>
    fold Powers.join (numeral 1) (select m i (numeral 1) x) (List.finRange d)))

def sampleTm (s : StateTm d Γ) := supply s (fun _ => numeral 1)

def syntaxOps (s t : StateTm d Γ) (u : RepliesTm d Γ) : Algebra (Fin d) (Tm Γ C) :=
  ⟨numeral 1,numeral 2,Powers.join,supply s,supply t,fun i x => .app (u i) x⟩

def Denotes (e : Assignment Counts Γ) (t : Tm Γ C) (u : Model C) := eval dark e t = u

theorem denotes_mul (e : Assignment Counts Γ) {x y u v}
    (p : Denotes e x u) (q : Denotes e y v) :
    Denotes e (Powers.join x y) (mult u v) := by
  unfold Denotes at p q
  subst u
  subst v
  rfl

theorem eval_token (e : Assignment Counts Γ) (m : Mode (Fin d)) (i) :
    eval dark e (tokenTm m i) = token m i := by
  rw [tokenTm,eval_guard,token,tokenBody]
  apply congrArg guardBox
  apply eval_pack
  intro Δ ρ x v _
  apply fold_related (r := Denotes v) (eval_n v 1) (denotes_mul v)
  intro j
  unfold select
  split
  · rfl
  · exact eval_n _ _

theorem token_closed (m : Mode (Fin d)) (i) : closed (Box d) (token m i) :=
  ⟨tokenTm _ _,eval_token _ _ _⟩

theorem eval_sample (e : Assignment Counts Γ) (s : StateTm d Γ) :
    eval dark e (sampleTm s) = sample (eval dark e s) := by
  rw [sampleTm,eval_supply,sample]
  simp only [eval_n]

theorem eval_op (e : Assignment Counts Γ) (s : StateTm d Γ)
    {x y} (h : ∀ i, Denotes e (x i) (y i)) :
    Denotes e (supply s x) (offer (eval dark e s) y) := by
  unfold Denotes
  rw [eval_supply]
  exact congrArg _ (funext h)

theorem eval_recipe (e : Assignment Counts Γ) (s t : StateTm d Γ) (u : RepliesTm d Γ)
    (x : Tm Γ C) (p : Recipe (Fin d)) :
    eval dark e (use (syntaxOps s t u) x p) =
    use (arithmetic (eval dark e s) (eval dark e t) (fun i => eval dark e (u i)))
      (eval dark e x) p := by
  have a : Related (Denotes e) (syntaxOps s t u)
      (arithmetic (eval dark e s) (eval dark e t) (fun i => eval dark e (u i))) := by
    refine ⟨eval_n _ _,eval_n _ _,denotes_mul e,eval_op e s,eval_op e t,?_⟩
    intro i x y k
    exact congrArg (eval dark e (u i)) k
  exact a.use (x := x) rfl p

end Matching.Adversary.Arena.Code
