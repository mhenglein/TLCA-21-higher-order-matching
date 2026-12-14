import MaskWordLists
import MaskWordLower

/-! The fixed six-row obstruction with growing arity. -/
namespace Matching.MaskWord

open Rows CallSource

variable {m n k : Nat}

theorem rejected {hk : 6 ≤ k} (big : 16*n - 4 ≤ k) (pos : 2 ≤ n) (less : m < n) :
    ¬ Der K M.interp k (grid M hk (env n m)) O wanted true := by
  intro p
  obtain ⟨_,r,g⟩ := gate p
  obtain ⟨u,v,h⟩ := past_check r g
  exact (Nat.not_le_of_lt less) (enough pos (two_orders big pos u v h))

theorem reject_tests {hk : 6 ≤ k} (big : 16*n - 4 ≤ k) (pos : 2 ≤ n) (less : m < n)
    {v : Fin 6 → B} (p : Gives (grid M hk (env n m)) O v) :
    ¬ shows M O (fun _ => 0) v letters := by
  intro h
  have e : v = wanted := funext (fun i => exact_wanted (h i))
  exact rejected big pos less (hk := hk) (e ▸ p)

theorem no_term (pos : 2 ≤ n) (less : m < n) :
    ¬ Built M K (env n m) O (fun _ => 0) letters := by
  rintro ⟨t,u,r⟩
  have hk : 6 ≤ 16*n - 4 := by omega
  exact reject_tests (hk := hk) (Nat.le_refl _) pos less
    (evaluate (w := grid M hk (env n m)) t u (fun i => env n m i) (fun i => given_long ⟨i,rfl⟩)) r

theorem delay (hk : 6 ≤ k) (big : 4^k ≤ n) (pos : 2 ≤ n) :
    Gives (grid M hk (env n (n-1))) O wanted ∧
    shows M O (fun _ => 0) wanted letters ∧
    ¬ Built M K (env n (n-1)) O (fun _ => 0) letters ∧
    ∀ j, ∀ h : 6 ≤ j, 16*n - 4 ≤ j →
      ¬ Gives (grid M h (env n (n-1))) O wanted :=
  ⟨accepted hk big (by omega),read_wanted,no_term pos (by omega),
    fun _ _ e => rejected e pos (by omega)⟩

end Matching.MaskWord
