import FastPrepStreamScan

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace Frame
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


variable {A : α → Array γ} {e : Codec γ}

namespace Moments
open Level

theorem cappedPower (hn : Num W.env n) (hp : Num W.env p) (k : ℕ) :
    Num W.env (fun x ↦ n x ^ min (p x) k) := by
  induction k with
  | zero => exact (Num.const 1).eq (by intro; rw [Nat.min_zero,pow_zero])
  | succ k ih =>
    apply (Num.select (Codec.testLt (Num.const k) hp) (hn.pow (k+1)) ih).eq
    intro x
    split
    · rw [min_eq_right (by omega : k+1 ≤ p x)]
    · rw [min_eq_left (by omega : p x ≤ k),min_eq_left (by omega : p x ≤ k+1)]

theorem power (hn : Num W.env n) (hp : Num W.env p) (hk : ∀ x, p x ≤ k) :
    Num W.env (fun x ↦ (n x)^(p x)) :=
  (cappedPower hn hp k).eq (by intro x; rw [min_eq_left (hk x)])

def rows (W : World α) (p : α → ℕ) (x : α) := powerRow (p x) ((W.N x).sqrt+1)

theorem rowSize (W : World α) (p : α → ℕ) (x : α) :
    (rows W p x).size = (W.N x).sqrt+1+1 := by rw [rows,powerRow,scanSize]

theorem rowWidth (hk : ∀ x, p x ≤ k) :
    SmallItems W Codec.unsigned (rows W p) := by
  apply SmallItems.ofGet (z := 0)
  refine ⟨k+2,?_⟩
  intro x _ i _ z hz
  change z ∈ [(((rows W p x).getD i 0 : ℕ):ℤ)] at hz
  rw [List.mem_singleton] at hz
  subst z
  apply TransferWidth.smallNat
  have hp := precisionPos (W.N x)
  have hl := sqrtFits (N := W.N x) le_rfl
  have hd : (W.N x).sqrt+1 ≤ 2^(2*precision (W.N x)) := by
    rw [two_mul,pow_add]
    have h2 : 2 ≤ 2^precision (W.N x) := Nat.le_self_pow hp.ne' _
    have hu := Nat.mul_le_mul_left (2^precision (W.N x)) h2
    omega
  apply (RegularCount.scanBound hl (hk x) (le_refl _) i).trans
  apply (Nat.mul_le_mul_right _ hd).trans
  rw [← pow_mul,← pow_add,Nat.add_mul,mul_comm (precision (W.N x)),add_comm]
end Moments
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
