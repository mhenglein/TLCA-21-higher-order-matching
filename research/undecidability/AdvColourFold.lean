import AdvColourChoice
import AdvBranchHost

/-! Aggregate every test by composition at one fixed type. Each of
seven trials has a fixed list of possible supplies and a fixed observer. -/
namespace Matching.Adversary.Colours

open Trim
open Powers (fixes)

abbrev Host := (P ⇒ A) ⇒ A
abbrev Judge := P ⇒ A
abbrev Unknown := Host ⇒ Judge ⇒ A

variable {Γ : Ctx} {n : Nat}

def serial : Tm Γ (A ⇒ A ⇒ A) :=
  .lam (.lam (.lam (.app (.var (.vs (.vs .vz))) (.app (.var (.vs .vz)) (.var .vz)))))

def thenDo (s t : Tm Γ A) : Tm Γ A := .app (.app serial s) t

theorem respects {s t : Tm [] A} (h : Conv s t) : fixes s ↔ fixes t := by
  have p := Conv.app h (Conv.refl one)
  have q := Conv.app h (Conv.refl two)
  exact ⟨fun ⟨a,b⟩ => ⟨p.symm.trans a,q.symm.trans b⟩,fun ⟨a,b⟩ => ⟨p.trans a,q.trans b⟩⟩

theorem serial_test (s t : Tm [] A) : fixes (thenDo s t) ↔ fixes s ∧ fixes t := by
  rw [← Powers.factors_fix]
  have p (x : Tm [] C) : Conv (.app (thenDo s t) x) (.app s (.app t x)) := by
    apply by_eval
    intro e
    rfl
  exact ⟨fun ⟨a,b⟩ => ⟨(p _).symm.trans a,(p _).symm.trans b⟩,
    fun ⟨a,b⟩ => ⟨(p _).trans a,(p _).trans b⟩⟩

def add : Tm Γ (P ⇒ Host ⇒ Host) :=
  .lam (.lam (.lam (thenDo (.app (.var .vz) (.var (.vs (.vs .vz))))
    (.app (.var (.vs .vz)) (.var .vz)))))

def fan : List Mask → Tm [] Host
  | [] => .lam I
  | m :: ms => .app (.app add (code m)) (fan ms)

theorem fan_test (ms : List Mask) (k : Tm [] Judge) :
    fixes (.app (fan ms) k) ↔ ∀ m ∈ ms, fixes (.app k (code m)) := by
  induction ms with
  | nil =>
    refine ⟨fun _ _ h => (nomatch h),fun _ => ?_⟩
    exact ⟨by apply by_eval; intro e; rfl,by apply by_eval; intro e; rfl⟩
  | cons m ms ih =>
    have e : Conv (.app (fan (m :: ms)) k) (thenDo (.app k (code m)) (.app (fan ms) k)) := by
      apply by_eval
      intro e
      rfl
    rw [respects e,serial_test,ih,List.forall_mem_cons]

def checkPair : Tm Γ (Judge ⇒ Judge ⇒ Judge ⇒ Judge) :=
  .lam (.lam (.lam (.lam
    (.app Powers.mult (Powers.join
      (.app (.app (.var (.vs (.vs (.vs .vz)))) (.var .vz)) one)
      (.app (.app (.var (.vs (.vs .vz))) (.var .vz))
        (.app (.app (.var (.vs .vz)) (.var .vz)) two)))))))

def check (c : Hue) : Tm Γ Judge :=
  .app (.app (.app checkPair (project (fun _ => true))) (project (singleM c))) (project (others c))

theorem check_apply (a b c : Tm [] Judge) (v : Tm [] P) (z : Tm [] C) :
    Conv (.app (.app (.app (.app (.app checkPair a) b) c) v) z)
      (Powers.join (Powers.join (.app (.app a v) one)
        (.app (.app b v) (.app (.app c v) two))) z) := by
  apply by_eval
  intro g
  simp only [eval,checkPair,Powers.join]
  rfl

theorem check_iff (v : Tm [] P) (c : Hue) :
    fixes (.app (check c) v) ↔ Conv (exclusive v c) one := by
  have e (z : Tm [] C) :
      Conv (.app (.app (check c) v) z) (Powers.join (exclusive v c) z) :=
    check_apply _ _ _ v z
  constructor
  · intro h
    exact ((Powers.join_one _ _).mp ((e _).symm.trans h.1)).1
  · intro h
    have w (z : Tm [] C) : Conv (.app (.app (check c) v) z) z := by
      apply (e _).trans
      apply (Conv.app (Conv.app (.refl _) h) (.refl _)).trans
      apply by_eval
      intro g
      rfl
    exact ⟨w _,w _⟩

structure Trial where
  masks : List Mask
  look : Tm [] Judge

def plainTest : Trial := ⟨(List.finRange 3).map singleM,project (fun _ => true)⟩
def sameTest (c : Hue) : Trial := ⟨[singleM c],project (singleM c)⟩
def groupedTest (c : Hue) : Trial := ⟨[singleM c,others c],check c⟩

def tests := plainTest :: (List.finRange 3).map sameTest ++ (List.finRange 3).map groupedTest

theorem count : tests.length = 7 := rfl

def meets (v : Tm (Scope n) P) (t : Trial) :=
  ∀ x : Profile n, (∀ i, x i ∈ t.masks) → fixes (.app t.look (value v x))

theorem plain_iff (v : Tm (Scope n) P) :
    meets v plainTest ↔ ∀ u, fixes (dia (value v (plain u))) := by
  constructor
  · intro h u
    exact h _ (fun i => List.mem_map.mpr ⟨_,List.mem_finRange (u i),rfl⟩)
  · intro h x p
    have q (i) : ∃ c, singleM c = x i := by
      obtain ⟨c,_,e⟩ := List.mem_map.mp (p i)
      exact ⟨_,e⟩
    let u (i) := Classical.choose (q i)
    have a : plain u = x := funext fun i => Classical.choose_spec (q i)
    rw [← a]
    exact h u

theorem same_iff (v : Tm (Scope n) P) (c : Hue) :
    meets v (sameTest c) ↔ fixes (arm (value v (plain (fun _ => c))) (singleM c)) := by
  constructor
  · exact fun h => h _ (fun _ => .head _)
  · intro h x p
    have eq : x = plain (fun _ => c) := funext fun i => List.mem_singleton.mp (p i)
    rw [eq]
    exact h

theorem grouped_iff (v : Tm (Scope n) P) (c : Hue) :
    meets v (groupedTest c) ↔ ∀ u, Conv (exclusive (value v (split c u)) c) one := by
  constructor
  · intro h u
    apply (check_iff _ _).mp
    apply h
    intro i
    unfold split
    split
    · exact .head _
    · exact .tail _ (.head _)
  · intro h x p
    have q (i) : ∃ b : Bool, (if b then singleM c else others c) = x i := by
      rcases List.mem_cons.mp (p i) with e|e
      · exact ⟨true,e.symm⟩
      · exact ⟨false,(List.mem_singleton.mp e).symm⟩
    let u (i) := Classical.choose (q i)
    have eq : split c u = x := funext fun i => Classical.choose_spec (q i)
    rw [← eq]
    exact (check_iff _ _).mpr (h _)

theorem checked_iff (v : Tm (Scope n) P) : (∀ t ∈ tests, meets v t) ↔ Checked v := by
  simp only [tests,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_map,
    List.mem_finRange,true_implies, and_assoc,plain_iff,same_iff,grouped_iff]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun h => ⟨h.ordinary,h.agrees,h.grouped⟩⟩

end Matching.Adversary.Colours
