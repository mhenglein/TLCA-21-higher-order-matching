import ScanLimitTable
import ScanBoundedWords

namespace Matching.Scan.Limit

open HOM.Computability
open HOM.Computability.Printing (eff_foldr)
variable {A B X : Type} {i : X → Data}

abbrev Pr := HOM.Computability.Code
abbrev bits := HOM.Computability.Printing.bitsCode

def flatten : Data → List Bool
  | .nil => [false]
  | .pair x y => true :: (flatten x ++ flatten y)

theorem unambiguous (x z : Data) (l r : List Bool)
    (e : flatten x ++ l = flatten z ++ r) : x = z ∧ l = r := by
  induction x generalizing z l r with
  | nil => cases z <;> simp_all [flatten]
  | pair x y ih jh =>
    cases z with
      | nil => simp [flatten] at e
      | pair a b =>
        simp only [flatten,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at e
        obtain ⟨h,k⟩ := ih a _ _ e
        obtain ⟨u,v⟩ := jh b _ _ k
        exact ⟨by rw [h,u],v⟩

def tick : Pr :=
  let node := HOM.Computability.Code.seq .left .left
  let rest := HOM.Computability.Code.seq .left .right
  .cond node
    (.pair (.pair (.seq node .left) (.pair (.seq node .right) rest))
      (.pair (.constant .yes) .right))
    (.pair rest (.pair (.constant .nil) .right))

abbrev loop := HOM.Computability.Code.loop .left tick

theorem visit (x xs : Data) (a : List Bool) (out : Data)
    (k : Eval loop (.pair xs (bits ((flatten x).reverse ++ a))) out) :
    Eval loop (.pair (.pair x xs) (bits a)) out := by
  induction x generalizing xs a with
  | nil =>
    exact .more .left (.no (.seq .left .left)
      (.pair (.seq .left .right) (.pair .constant .right))) k
  | pair x y ih jh =>
    simp only [flatten,List.reverse_cons,List.reverse_append,List.append_assoc,
      List.singleton_append] at k
    have p := ih (.pair y xs) (true :: a) (jh xs ((flatten x).reverse ++ true :: a) k)
    exact .more .left (.yes (.seq .left .left)
      (.pair (.pair (.seq (.seq .left .left) .left)
        (.pair (.seq (.seq .left .left) .right) (.seq .left .right)))
        (.pair .constant .right))) p

theorem eff_flatten : Effective id bits flatten := by
  have rev : Effective id bits (fun x => (flatten x).reverse) := by
    refine ⟨.seq (.pair (.pair .input (.constant .nil)) (.constant .nil)) (.seq loop .right),?_⟩
    intro x
    have k : Eval loop (.pair Data.nil (bits ((flatten x).reverse ++ [])))
        (.pair .nil (bits (flatten x).reverse)) := by
      rw [List.append_nil]
      exact .done .left
    exact .seq (.pair (.pair .input .constant) .constant) (.seq (visit x _ [] _ k) .right)
  exact eff_congr (eff_reverse rev) fun _ => List.reverse_reverse _

end Matching.Scan.Limit
