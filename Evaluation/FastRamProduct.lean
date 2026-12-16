import FastRamEmit
import FastRamMultiply
import FastFractionBounds

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ} {x y : ℤ}

-- Two's complement inside the arithmetic blocks, interpreted only on
-- proven signed ranges. No sign bit instruction is assumed.
def high (w : ℕ) : Word w := alu .add (alu .shr (alu .sub 0 1) 1) 1

theorem highEq (hw : 0 < w) : high w = (2:Word w)^(w-1) := by
  have ht : 2^w = 2^(w-1)*2 := by
    conv => lhs; rw [show w=w-1+1 by omega,pow_succ]
  have hp : 0 < 2^(w-1) := by positivity
  have hv : (alu .sub (0:Word w) 1).val = 2^w - 1 := by
    simp only [alu,wrap,oneVal hw,Fin.val_zero,Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  have he : (alu .shr (alu .sub (0:Word w) 1) 1).val + 1 = 2^(w-1) := by
    rw [half hw,hv,ht]
    omega
  apply Fin.ext
  rw [high,addEq,Fin.val_add,oneVal hw,he]
  have hh : ((2^(w-1):ℕ):Word w) = 2^(w-1) := by push_cast; rfl
  rw [← hh,Fin.val_natCast]

theorem valSigned {x : ℤ} (h : 0 ≤ x) (g : x < (2:ℤ)^w) :
    ((x:Word w).val:ℤ) = x := by
  have ht : x.toNat < 2^w := by exact_mod_cast (show (x.toNat:ℤ) < 2^w by omega)
  have he : (x:Word w) = (x.toNat:Word w) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg h]
  rw [he,valNat ht,Int.toNat_of_nonneg h]

theorem legal (u : Block) (a : ℕ) {r : Reg} {l : ℕ} (h : Instr.branch r l ∈ u.emit a) :
    l ≤ a+u.len := by
  induction u generalizing a with
  | one | op | input => simp [Block.emit] at h
  | seq u v iu iv =>
    rw [Block.emit,List.mem_append] at h
    rw [Block.len]
    rcases h with h|h
    · have := iu _ h; omega
    · have := iv _ h; omega
  | guard x u ih =>
    rw [Block.emit,List.mem_cons] at h
    rw [Block.len]
    rcases h with h|h
    · cases h; omega
    · have := ih _ h; omega
  | loop x u ih =>
    rw [Block.emit,List.mem_cons,List.mem_append] at h
    rw [Block.len]
    rcases h with h|h|h
    · cases h; omega
    · have := ih _ h; omega
    · simp at h; omega

-- Decode a signed register by translating its most significant bit.
def decode (x : Word w) : ℤ := ((alu .add x (high w)).val:ℤ) - 2^(w-1)
def output (s : Bank w) : VecZ := (decode (s 4),decode (s 5))

theorem decoded {x : ℤ} (hx : Width.Small R x) (hw : R+1 < w) :
    decode (x:Word w) = x := by
  have ht := abs_lt.mp (show |x| < (2:ℤ)^(w-1) from
    lt_of_le_of_lt hx (pow_lt_pow_right₀ (by decide) (by omega)))
  have he : (2:ℤ)^w = (2:ℤ)^(w-1)*2 := by
    conv => lhs; rw [show w=w-1+1 by omega,pow_succ]
  have hi : high w = Int.cast ((2:ℤ)^(w-1)) := by rw [highEq (by omega)]; push_cast; rfl
  rw [decode,addEq,hi,← Int.cast_add,valSigned (by omega) (by omega),add_sub_cancel_right]

def PerformsProduct (N w : ℕ) (x y : ℤ) :=
  Fits (program multiply) N w N ∧
  ∀ (s : Bank w) (mem : ℕ → Word w), s 0 = (x:Word w) → s 1 = (y:Word w) →
    ∃ t j c, Runs (program multiply) N (⟨0,s,mem⟩ : State w)
      ⟨multiply.len,t,mem⟩ j c ∧ j ≤ 10*w+3 ∧ c ≤ 6*w*(10*w+3) ∧ decode (t 2) = x*y

theorem productRuns (hN : 2^32 ≤ N) (hn : N < 2^w) (h : Width.Small R (x*y))
    (hw : R+1 < w) : PerformsProduct N w x y := by
  constructor
  · refine ⟨le_rfl,hn,hn.le,?_,?_⟩
    · have h : (program multiply).length ≤ 64 := by decide
      omega
    · intro r j h
      rw [program,List.mem_append] at h
      rw [program,List.length_append,emitLen,List.length_singleton]
      rcases h with h | h
      · have := legal _ _ h; omega
      · simp at h
  · intro s mem h0 h1
    obtain ⟨t,⟨k,hk,hb⟩,_,he⟩ := multiplySpec (by omega : 0 < w) (mem 0) s
    obtain ⟨cost,hr⟩ := hb.runs (show 0 < N by omega)
    refine ⟨t,_,cost,hr,by omega,(runBound (by omega) hr).trans
      (Nat.mul_le_mul_left _ (by omega)),?_⟩
    rw [he,h0,h1,← Int.cast_mul,decoded h hw]


#print axioms productRuns
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
