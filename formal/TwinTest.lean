import TwinMix

/-! Three tests of one site. Two read the same word, measuring
the product and the total left count. The third reads the right
count on a word which uses only the right letter. -/
namespace Matching.Twin

open Choice (Want)

abbrev Script := List (Tm [] Want)
abbrev Unary := Note → Note
abbrev Body := Unary → Unary → Note

inductive Test where
  | order | count | other

def Test.side : Test → Bool
  | .order | .count => true
  | .other => false

def Test.run : Test → Unary → Body → Note
  | .order => times
  | .count => fun h f => f h id
  | .other => fun h f => f id h

def Test.price : Test → Word → Nat
  | .order => fun w => front w * qr w
  | .count => pl
  | .other => qr

def site (s : Test) (t : Tm [] Want) (h : Unary) (x : Note) : Note :=
  s.run h fun p q => eval muted dark t (signal s.side) (first s.side p x) (last q)

def power (s : Test) (t : Tm [] Want) := s.price (report t s.side).1
def keeps (s : Test) (t : Tm [] Want) := (report t s.side).2

theorem read (s : Test) (t : Tm [] Want) (h : Unary) (x : Note) :
    site s t h x = pow h (power s t) (if keeps s t then x else lost) := by
  simp only [site,expands,render,power,keeps]
  cases s
  · exact product h _ _
  · exact pow_left h _ _
  · exact pow_right h _ _

def Pass (s : Test) (t : Tm [] Want) := power s t = 1 ∧ keeps s t = true

theorem decode {t : Tm [] Want} (h : ∀ s, Pass s t) : Exact t := by
  obtain ⟨p,r⟩ := h .order
  obtain ⟨q,_⟩ := h .count
  obtain ⟨b,k⟩ := h .other
  constructor
  · exact Prod.ext (recover q p) r
  · have e := zero_left t
    change qr (report t false).1 = 1 at b
    change (report t false).2 = true at k
    rw [b,k] at e
    exact Prod.ext e k

end Matching.Twin
