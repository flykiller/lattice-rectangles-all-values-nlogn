import FastPrepExactCoord

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 240000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


variable {d : α → ℕ} {u' v' : α → Digits.Code} {z : α → ℂ}
open Line.ZTransform


namespace Algebraic
open Nodal (orders)
variable {l : ℕ} {u v : Digits.Code} {x' y' : ℝ} {a' : α → PairZ}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ

def guardBits (l b : ℕ) := Nat.clog 2 (b+1)*(4*l)+2

theorem clear (hn : 0 < l) (hu : CyclicRow.Exact l u x') (hx : 0 < x') (hb : u.bound ≤ m) :
    4 ≤ x' * 2^guardBits l m := by
  have he := CyclicRow.separated hn hu (by exact_mod_cast hx.ne')
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] at he
  have hd : CyclicRow.depth l u ≤ Nat.clog 2 (m+1)*(4*l) :=
    Nat.mul_le_mul_right _ (Nat.clog_mono_right 2 (Nat.succ_le_succ hb))
  have hg := he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd) hx.le)
  rw [guardBits,pow_add]
  linarith only [hg]

def below (l : ℕ) (u : Digits.Code) :=
  let b := guardBits l (u.bound+u.bound)
  (((u.eval b).1-2)/2^b).toNat

theorem belowTest (hn : 0 < l) (hu : CyclicRow.Exact l u x') (ha : 0 < a) :
    below l u < a ↔ x' ≤ (a:ℝ) := by
  let b := guardBits l (u.bound+u.bound)
  have he := abs_le.mp (CyclicRow.scaled hu b)
  have ht : below l u < a ↔ ((u.eval b).1:ℝ)-2 < (a:ℝ)*2^b := by
    change (((u.eval b).1-2)/(2:ℤ)^b).toNat < a ↔ _
    have hf (z : ℤ) : z.toNat < a ↔ z < (a:ℤ) := by omega
    rw [hf,Int.ediv_lt_iff_lt_mul (by positivity)]
    exact_mod_cast Iff.rfl
  rw [ht]
  constructor
  · intro h
    by_contra! hlt
    have hc := (Cert.good hu).bounded
    rw [Complex.norm_real,Real.norm_eq_abs] at hc
    have hg : a ≤ u.bound := by
      exact_mod_cast hlt.le.trans ((le_abs_self x').trans hc)
    have hw : 4 ≤ (x'-(a:ℝ))*2^b :=
      clear hn (hu.minus (CyclicRow.natural l a)) (sub_pos.mpr hlt) (Nat.add_le_add_left hg _)
    linarith only [hw,he.1,h]
  · intro h
    have hv := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 2^b by positivity)
    linarith only [he.2,hv]
end Algebraic
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
