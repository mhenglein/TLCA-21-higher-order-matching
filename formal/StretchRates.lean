import StretchLocal

namespace Matching.StretchOps

open Callback
open Ground (higher)

def rate (F : Frame) (a : Ty) := max (blockFee a) (F.table a).rows.length

def Scale (F : Frame) (M : Nat) (a : Ty) := ∀ b ∈ a.pieces, rate F b ≤ M

def Context (F : Frame) (M : Nat) (Γ : Ctx) := ∀ a ∈ Γ, Scale F M a
def Alphabet (F : Frame) (M : Nat) (A : Sig) := ∀ a j, Allowed A a j → Scale F M a

variable {Γ : Ctx} {a b : Ty} {F : Frame} {M : Nat} {A : Sig}

theorem Scale.split (h : Scale F M (a ⇒ b)) : Scale F M a ∧ Scale F M b :=
  ⟨fun _ m => h _ (List.mem_cons_of_mem _ (List.mem_append_left _ m)),
    fun _ m => h _ (List.mem_cons_of_mem _ (List.mem_append_right _ m))⟩

theorem Scale.self (h : Scale F M a) : blockFee a ≤ M ∧ (F.table a).rows.length ≤ M :=
  Nat.max_le.mp (h _ a.mem_pieces)

theorem Scale.limited (h : Scale F M a) : Limited M a := by
  induction a with
  | atom => trivial
  | arr a b ih iu => exact ⟨h.split.1.self.1,ih h.split.1,iu h.split.2⟩

theorem Context.range (h : Context F M Γ) : InRange M Γ := fun _ p => (h _ p).limited

theorem Context.enter (h : Context F M Γ) (p : Scale F M a) : Context F M (a :: Γ) :=
  fun _ m => (List.mem_cons.mp m).elim (fun q => q.symm ▸ p) (h _)

theorem Alphabet.symbols (h : Alphabet F M A) : Symbols M A :=
  fun _ _ p => (h _ _ p).limited

theorem lengths (F : Frame) (a : Ty) (Γ : Ctx) :
    (F.environments (a :: Γ)).rows.length =
      (F.table a).rows.length * (F.environments Γ).rows.length := by
  simp only [Frame.environments,Table.image,Table.product,List.length_map,List.length_flatMap,
    List.map_const',List.sum_replicate_nat]

theorem Context.size (h : Context F M Γ) :
    (F.environments Γ).rows.length ≤ (M+1)^Γ.length := by
  induction Γ with
  | nil => exact Nat.le_refl 1
  | cons a Γ ih =>
    rw [lengths,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))
      (Nat.le_succ_of_le (h _ List.mem_cons_self).self.2)

def billAt (F : Frame) (M n : Nat) := (M+1)^n * peak (F.pool.map costOf) * M

theorem bill_mono {k l : Nat} (e : k ≤ l) : billAt F M k ≤ billAt F M l :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) e))

theorem Context.cost (h : Context F M Γ) : localBill F Γ * M ≤ billAt F M (higher Γ).length :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Context.size (F := F) (M := M) (Γ := higher Γ) (fun _ m => h _ (Ground.higher_subset _ m))))

end Matching.StretchOps
