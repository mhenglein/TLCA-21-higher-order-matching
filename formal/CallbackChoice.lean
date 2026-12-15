import CallbackRowTerm

namespace Matching.Callback

open CompleteHead (Clean)

variable {Γ Δ : Ctx} {i m n d : Nat} {B : Labels Γ} {A : Sig} {e : Env Γ}
  {w : Args Γ i m} {j : Fin m} {X : Batch Γ (K i)}
  {y : Var Γ (H i m)} {g : Panel Γ i m} {t : Tm Δ (H i m)}

theorem kept (e : Env Γ) (eq : e y = value false (names false) t)
    {k : Mode} (ne : k ≠ some n) :
    readings e (replaceAt y g w j n X) k =
      host (value false (names false) t) (table e w j X k) := by
  unfold readings replaceAt extra
  rw [ite_eq_right ne,eval_rows]
  exact congrArg (fun a => host (i := i) a (table e w j X k)) eq

theorem changed (e : Env Γ) (eq : e y = value false (names false) t)
    (u : X none = w j) (q : loadG e g = gates (host (e y))) (n : Nat) :
    readings e (replaceAt y g w j n X) (some n) =
      short (gates (host (value false (names false) t))) (table e w j X none) j := by
  unfold readings replaceAt
  rw [extra_here,eval_rows,run_program,q,eq,initial e u]

theorem Sound.paid (h : Input B d e) (eq : e y = value false (names false) t)
    (q : loadG e g = gates (host (e y))) (u : Edits A B true n (w j) X) (s : Sound B n X) :
    Paid (readings e (replaceAt y g w j n X)) :=
  splice (F := readings e (replaceAt y g w j n X)) t (vary_input h s)
    (fun _ _ => h.cold _) (fun _ _ => h.trust _) n (kept _ eq (by simp))
    (fun _ p => kept _ eq (fun l => p (Option.some.inj l))) (changed _ eq u.start q _)

theorem Sound.bank {y : Var Γ (H i (m+1))} {g : Panel Γ i (m+1)}
    {v : Args Γ i (m+1)} {k : Fin (m+1)}
    (p : B y = .bank g) (clean : ∀ j, Clean A true (v j))
    (h : Edits A B true n (v k) X) (s : Sound B n X) :
    Sound B (n+1) (replaceAt y g v k n X) := by
  apply Sound.ground (Edits.bank p clean h).fixed
  intro d e r
  have z : Spec e (B y) (e y) := r.spec y
  rw [p] at z
  obtain ⟨_,_,a,b⟩ := z
  exact Sound.paid r a b h s

end Matching.Callback
