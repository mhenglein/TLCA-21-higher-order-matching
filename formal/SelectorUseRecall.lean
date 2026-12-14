import SelectorUseWord

namespace Matching.SelectorUse

open Matching.Examples Counting Recall

theorem replay_only (m j : Nat) (u : Tm (stack j) A) (l : Long u)
    (w : ∀ b, read (input b j) u = word b m) (ρ : Ren (stack m) (stack j)) (p : Weak ρ) :
    u = ren ρ (replay m) := by
  induction m generalizing u with
  | zero =>
    have y : ρ (mainVar 0) = mainVar j :=
      Var.inj ((p _).trans ((Live.root_id 0).trans (Live.root_id j).symm))
    rw [base_word _ _ l w,replay,ren,ren,y]
    rfl
  | succ m ih =>
    obtain ⟨y,h,v,k,rfl,z⟩ := decode m j u l w
    change Ren (D :: stack m) (stack j) at ρ
    have r : y = ρ .vz := Var.inj (h.trans ((Recall.length m).symm.trans (p .vz).symm))
    erw [replay,ren,ren,ren_ren,r,ih v k z (fun x => ρ (.vs x)) (fun x => p (.vs x))]
    rfl

theorem collect_only (n j : Nat) (u : Tm (stack j) A) (l : Long u)
    (w : ∀ b, read (input b j) u = task b n j) : u = collect n j := by
  induction n generalizing j with
  | zero =>
    have e := replay_only j j u l w (fun x => x) weak_id
    rw [ren_id] at e
    exact e
  | succ n ih =>
    obtain ⟨v,k,rfl⟩ := must_call n j u l w
    have e := ih (j+1) v k (advance n j v w)
    rw [e]; rfl

/-- The growing-width family has a unique closed long answer,
even with arbitrary additional rigid symbols. -/
theorem unique (n : Nat) (σ : Sub [Y] []) (s : Solves (instanceAt n) σ)
    (l : Long (σ .vz)) : σ .vz = solution n := by
  have h : nf (sub σ Counting.left) = nf (target n) := Conv.same_nf s
  rw [left_nf,target_code] at h
  generalize e : σ .vz = u at l h ⊢
  cases l with
  | lam l =>
    rename_i t
    apply congrArg Tm.lam
    apply collect_only n 0 t l
    intro b
    change read (extend (sample (bin b)) reflectVars) t = output (bin b) n (word b 0)
    rw [word,bin]
    split
    · exact (Code.app.inj h).2.2
    · exact (Code.app.inj (Code.app.inj h).2.1).2.2

end Matching.SelectorUse
