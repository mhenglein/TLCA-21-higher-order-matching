import CallbackClass

/-! One selected child varies, all other callback functions stay
fixed. They may receive different operands on every reentry. -/
namespace Matching.Callback

variable {Γ : Ctx} {m i d : Nat} {R : Rows m} {j : Fin m} {F : Measure}

theorem Changes.tagged (h : Changes i d j R)
    (siblings : ∀ p, p ≠ j → Trusted d (K i) (R none p))
    (t : Tm Γ (H i m)) :
    Paid (fun k => host (value true (names true) t) (R k)) := by
  obtain ⟨E,_,s⟩ := h.selected.strong
  have all (p : Fin m) : Strong E (K i) d (fun k => R k p) := by
    by_cases e : p = j
    · subst p; exact s
    · have q : (fun k => R k p) = (fun _ => R none p) := funext (fun _ => h.others _ _ e)
      rw [q]; exact siblings _ e E
  have u := Strong.all (a := K i) (b := O i) (m := m) (x := R) (pass E d true t) all
  exact u.safe.2

theorem mirrored (r : Row m) (q : FreshRow i r) (t : Tm Γ (H i m)) :
    wash (host (value true (names true) t) r) = host (value false (names false) t) r :=
  Twin.all (a := K i) (b := O i) (m := m) (x := r) (y := r) (twins t true) q

/-- For each fixed syntactic trial, the cost of all single edits
below a child and of an edit of its caller is bounded by the score
of the original output. The bound does not depend on reentry depth. -/
theorem splice (t : Tm Γ (H i m)) (h : Changes i d j R) (c : ∀ k, FreshRow i (R k))
    (siblings : ∀ p, p ≠ j → Trusted d (K i) (R none p)) (l : Nat)
    (old : F none = host (value false (names false) t) (R none))
    (keep : ∀ k, k ≠ l → F (some k) = host (value false (names false) t) (R (some k)))
    (one : F (some l) = short (gates (host (value false (names false) t))) (R none) j) :
    Paid F :=
  (classify t).edit (x := Fin.elim0) h c
    (fun k => mirrored _ (c k) _) (h.tagged siblings t) l old keep one

end Matching.Callback
