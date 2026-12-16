import FastRamMemory

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {w b a N k i j x y : ℕ}

-- The radix follows from N alone, and is shared by all calls of a program.
def digitBits (N : ℕ) := precision N / 4
def radix (b : ℕ) := 2^b
def count (a : ℕ) := 5*a

theorem sizes (hn : 2^32 ≤ N) (ha : 0 < a) :
    let b := digitBits N
    let w := a*precision N
    0 < b ∧ b < w ∧ radix b * radix b ≤ N ∧ w ≤ b*count a ∧ 2*N ≤ 2^(w+1) := by
  intro b w
  have hc : ∀ k, precision N ≤ k ↔ N+2 ≤ 2^k :=
    fun _ ↦ Nat.clog_le_iff_le_pow (by decide)
  have hl : 32 < precision N :=
    lt_of_not_ge (fun h ↦ (show ¬N+2 ≤ 2^32 by omega) ((hc 32).mp h))
  have hp := Nat.le_mul_of_pos_left (precision N) ha
  have hb : b+b+1 < precision N := by unfold b digitBits; omega
  have hm : 2^(b+b+1) < N+2 := lt_of_not_ge (fun h ↦ (not_le.mpr hb) ((hc _).mpr h))
  rw [pow_succ,pow_add] at hm
  have hs : N+2 ≤ 2^w := (hc w).mp hp
  refine ⟨by unfold b digitBits; omega, by unfold w; omega, ?_, ?_, ?_⟩
  · unfold radix
    omega
  · unfold w
    rw [count,← Nat.mul_assoc,Nat.mul_comm a]
    exact Nat.mul_le_mul_right _ (by unfold b digitBits; omega)
  · rw [pow_succ]
    omega

def digit (b x i : ℕ) := x / (radix b)^i % radix b
def part (b x k : ℕ) := x % (radix b)^k

theorem digitLt (b x i : ℕ) : digit b x i < radix b :=
  Nat.mod_lt _ (by unfold radix; positivity)

theorem partStep (b x i : ℕ) : part b x (i+1) = part b x i + radix b^i * digit b x i := by
  rw [part, pow_succ, Nat.mod_mul]
  rfl

theorem partEnd (x : Word w) (h : w ≤ b*k) : part b x.val k = x.val := by
  rw [part,radix,← pow_mul]
  exact Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) h))

theorem digitIndex (b x y i j : ℕ) :
    digit b x i * radix b + digit b y j < radix b * radix b := by
  have hx := Nat.mul_le_mul_right (radix b) (digitLt b x i)
  rw [Nat.succ_mul] at hx
  exact (Nat.add_lt_add_left (digitLt b y j) _).trans_le hx

theorem shiftLeft (x y : Word w) (hy : y.val < w) :
    alu .shl x y = x * (radix y.val : Word w) := by
  rw [alu,ite_eq_left hy,Nat.shiftLeft_eq,wrapEq,Nat.cast_mul,castVal]
  rfl

theorem digitMask (x y : Word w) (hy : y.val = radix b - 1) :
    (alu .band x y).val = x.val % radix b := by
  rw [alu,hy]
  simp only [wrap,radix,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt ((Nat.mod_le _ _).trans_lt x.isLt)

theorem termEq (b i j : ℕ) (x y : Word w) :
    ((digit b x.val i * digit b y.val j : ℕ) : Word w) * (radix b : Word w)^(i+j) =
    ((radix b^i * digit b x.val i : ℕ) : Word w) *
      ((radix b^j * digit b y.val j : ℕ) : Word w) := by
  push_cast
  rw [pow_add]
  ring

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
