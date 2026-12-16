import FastCellBinary

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w j k : ℕ} {M T : Mem w}

namespace Cells
open Line
variable {ι : Type} {v : ι → ℤ} {addr : ι → ℕ} {D P : ℕ}

/-- A fixed expression, with an explicit placement for its input words.
    Division and rounding require a strictly positive denominator. -/
inductive Formula (ι : Type) where
  | input (i : ι)
  | nat (x : ℕ)
  | pair (o : Binary) (u v : Formula ι)

def Inputs (addr : ι → ℕ) (v : ι → ℤ) (k : ℕ) (M : Mem w) : Prop :=
  ∀ i, 9 ≤ addr i ∧ addr i < k ∧ M (addr i) = (v i:Word w)

theorem Inputs.keep (h : Inputs addr v k M) (hj : k ≤ j)
    (ht : ∀ i, 9 ≤ i → i < k → T i = M i) : Inputs addr v j T := by
  intro i
  obtain ⟨hl,hu,he⟩ := h i
  exact ⟨hl,hu.trans_le hj,(ht _ hl hu).trans he⟩

namespace Formula

def eval (v : ι → ℤ) : Formula ι → ℤ
  | .input i => v i
  | .nat x => x
  | .pair o l r => o.value (eval v l) (eval v r)

def valid (v : ι → ℤ) : Formula ι → Prop
  | .pair o l r => valid v l ∧ valid v r ∧ o.valid (eval v r)
  | .input _ => True
  | .nat _ => True

def scale (D : ℕ) : Formula ι → ℕ
  | .input _ => D
  | .nat x => Nat.clog 2 (x+1)
  | .pair _ l r => 2 * max (scale D l) (scale D r) + 2

def depth : Formula ι → ℕ
  | .pair _ l r => max (depth l) (depth r + 1)
  | .input _ => 1
  | .nat _ => 1

theorem depthPos (f : Formula ι) : 0 < f.depth := by
  cases f with
  | input _ | nat _ => exact Nat.zero_lt_one
  | pair _ l r => exact lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)

theorem small (f : Formula ι) (h : ∀ i, Width.Small (D*P) (v i)) (hp : 0 < P)
    (hv : f.valid v) : Width.Small (f.scale D*P) (f.eval v) := by
  induction f with
  | input i => exact h i
  | nat x =>
    have hx : x+1 ≤ 2^Nat.clog 2 (x+1) := Nat.le_pow_clog (by decide) _
    exact (TransferWidth.smallNat ((Nat.le_succ x).trans hx)).up (Nat.le_mul_of_pos_right _ hp)
  | pair o l r il ir =>
    obtain ⟨hl,hr,ho⟩ := hv
    let B := max (l.scale D) (r.scale D)
    have h1 : Width.Small (B*P) (l.eval v) :=
      (il hl).up (Nat.mul_le_mul_right _ (le_max_left _ _))
    have h2 : Width.Small (B*P) (r.eval v) :=
      (ir hr).up (Nat.mul_le_mul_right _ (le_max_right _ _))
    refine (o.small h1 h2 ho).up ?_
    rw [scale,Nat.add_mul,Nat.mul_assoc]
    unfold B
    omega

def emit (addr : ι → ℕ) (a c k : ℕ) : Formula ι → Code
  | .input i => stepAt a (addr i) (addr i) k (.op .band)
  | .nat x => Assignment.emit a (.literal k x)
  | .pair o l r =>
    emit addr a c k l ⋆ₘ emit addr a c (k+1) r ⋆ₘ o.emit a c k (k+1) k

def charge (addr : ι → ℕ) (a c k : ℕ) : Formula ι → ℕ
  | .input i => (stepAt a (addr i) (addr i) k (.op .band)).len
  | .nat x => (Assignment.emit a (.literal k x)).len
  | .pair _ l r =>
    charge addr a c k l + (charge addr a c (k+1) r + Binary.charge a c k (k+1) k)

end Formula
end Cells

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
