import FastCellFormula

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {a : ℕ} 

namespace Cells
open Line
variable {ι : Type}

theorem floorLenLe (ha : 1 ≤ a) (c : ℕ) : (floorCall a c).len ≤ floorTicks a c := by
  rw [floorCallLen,divisionLen,floorTicks,callTicks,divisionTicks,count]
  omega

theorem Binary.lenLe (o : Binary) (ha : 1 ≤ a) (c i j k : ℕ) :
    (o.emit a c i j k).len ≤ Binary.charge a c i j k := by
  have hd : (divArgs i j).len = 3 + ((i+3)+(j+3)) := by
    rw [divArgs,Code.len,Code.len,Code.len,loadAtLen,loadAtLen]
    rfl
  have he : (Code.cpu compareSigned).len = 3 := rfl
  have hr : (Code.cpu roundInputs).len = 3 := rfl
  have hu := ticksEq a
  have hf := floorLenLe ha c
  unfold Binary.charge
  cases o with
  | plus | minus =>
    rw [emit,stepAtLen,Arithmetic.emit,Code.len,Block.len]
    omega
  | times =>
    rw [emit,stepAtLen,Arithmetic.emit]
    omega
  | less =>
    rw [emit,testAt,Code.len,Code.len,he,fetchTwo,Code.len,loadAtLen,loadAtLen,storeAtLen]
    omega
  | quotient =>
    rw [emit,divideAt,Code.len,Code.len,hd,storeAtLen]
    omega
  | nearest =>
    rw [emit,roundAt,Code.len,Code.len,hd,storeAtLen,nearestCall,Code.len,hr]
    omega

theorem Formula.lenLe (f : Formula ι) (addr : ι → ℕ) (ha : 1 ≤ a) (c k : ℕ) :
    (f.emit addr a c k).len ≤ f.charge addr a c k := by
  induction f generalizing k with
  | input _ | nat _ => exact le_rfl
  | pair o l r il ir =>
    rw [emit,Code.len,Code.len,charge]
    exact Nat.add_le_add (il _) (Nat.add_le_add (ir _) (o.lenLe ha _ _ _ _))

/-- The factor in the word width can be chosen *after* fixing the expression
    and its division precision. This controls instruction addresses as well. -/
def Cubic (f : ℕ → ℕ) := ∃ B, ∀ a, f a ≤ B * (a+1)^3

namespace Cubic
variable {f g : ℕ → ℕ}

theorem const (k : ℕ) : Cubic (fun _ ↦ k) :=
  ⟨k,fun a ↦ Nat.le_mul_of_pos_right _ (by positivity)⟩

theorem linear : Cubic (fun a ↦ a) := by
  refine ⟨1,fun a ↦ ?_⟩
  rw [one_mul]
  exact (Nat.le_succ a).trans (Nat.le_self_pow (by decide) _)

theorem add (h : Cubic f) (j : Cubic g) : Cubic (fun a ↦ f a + g a) := by
  obtain ⟨B,hb⟩ := h
  obtain ⟨C,hc⟩ := j
  refine ⟨B+C,fun a ↦ ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add (hb _) (hc _)

theorem times (h : Cubic f) (k : ℕ) : Cubic (fun a ↦ k * f a) := by
  obtain ⟨B,hb⟩ := h
  refine ⟨k*B,fun a ↦ ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left k (hb _)

theorem product : Cubic ticks := by
  refine ⟨512,fun a ↦ ?_⟩
  unfold ticks
  ring_nf
  omega

theorem step (c i j k : ℕ) : Cubic (fun a ↦ Binary.charge a c i j k) := by
  have h := (product.times 3).add (const 100)
  have ht := (((h.times (divisionRounds c)).add (product.times 3)).add
    ((linear.times 5).times 9)).add (const 248)
  exact ((const (i+j+k+15)).add ((ht.add (const 16)).add (const 39))).add product

theorem room (h : Cubic f) : ∃ B, ∀ a ≥ B, ∀ N, 2^32 ≤ N → f a < 2^(a*precision N) := by
  obtain ⟨B,hb⟩ := h
  refine ⟨B+1,?_⟩
  intro a ha N hn
  have hp := (RegularCount.largeGrid hn).room
  calc
    _ ≤ 2^a*(2^a)^3 := (hb a).trans
      (Nat.mul_le_mul ((by omega : B ≤ a).trans Nat.lt_two_pow_self.le)
        (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=a)) _))
    _ = 2^(a+a*3) := by rw [pow_add,pow_mul]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by nlinarith only [ha,hp])

end Cubic

theorem Formula.cubic (f : Formula ι) (addr : ι → ℕ) (c k : ℕ) :
    Cubic (fun a ↦ f.charge addr a c k) := by
  induction f generalizing k with
  | input i =>
    simp only [charge,stepAtLen,Arithmetic.emit,Code.len,Block.len]
    exact Cubic.const _
  | nat x =>
    simp only [charge,Assignment.emit]
    exact Cubic.const _
  | pair o l r il ir => exact (il k).add ((ir (k+1)).add (Cubic.step c k (k+1) k))

end Cells

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
