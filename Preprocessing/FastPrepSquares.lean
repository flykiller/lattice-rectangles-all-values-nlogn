import FastPrepPiAccurate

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
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Squares
open Line.ZTransform
variable {z : α → VecZ}


def values (k : ℕ) (v : VecZ) (i : ℕ) : Fin 4 → ℤ :=
  let D := (2:ℤ)^(2*k)
  let t := Seeds.iterate D v i
  ![(↑(k-i):ℤ),D,t.1,t.2]

def row (n : α → ℕ) (z : α → VecZ) (x : α) := values (n x) (z x)

theorem loopSize {v : VecZ}
    (ht : Line.Fixed.fits (2*k+67) (Seeds.iterate (2^(2*k)) v i)) (j : Fin 4) :
    Width.Small (2*k+67) (values k v i j) := by
  fin_cases j
  · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 2*k+67 by omega)
    exact TransferWidth.smallNat ((Nat.sub_le _ _).trans (Nat.lt_two_pow_self.le.trans hh))
  · change |(2:ℤ)^(2*k)| ≤ 2^(2*k+67)
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by decide) (by omega)
  · exact Width.Small.up ht.1.le (Nat.sub_le _ _)
  · exact Width.Small.up ht.2.le (Nat.sub_le _ _)

theorem start (h : Shift (env W) n) (hv : V (env W) z) (j : Fin 4) :
    Z (env W) (fun x ↦ row n z x 0 j) := by
  fin_cases j
  · exact (unitLog h).val
  · have hd : Shift (env W) (fun x ↦ 2*n x) := by
      exact (h.add h).val.eq (fun _ ↦ by simp only [two_mul])
    exact hd.val
  · exact hv.re
  · exact hv.im

theorem next (n : α → ℕ) (z : α → VecZ) (j : Fin 4) :
    Z (line n (row n z)) (fun y ↦ row n z y.1 (y.2.val+1) j) := by
  let E := line n (row n z)
  have read := fun j ↦ Z.input (E := E) j
  have count : Num E (fun y ↦ n y.1-y.2.val) := read 0
  let v := fun y : Frame.Step n ↦ Seeds.iterate (2^(2*n y.1)) (z y.1) y.2
  have hv : V E v := ⟨read 2,read 3⟩
  have hd : Z E (fun y ↦ 2^(2*n y.1)) := read 1
  have hh : V E (fun y ↦ Seeds.iterate (2^(2*n y.1)) (z y.1) (y.2.val+1)) := by
    apply ((hv.mul hv).shrink hd).eq
    intro y
    simp only [v,Seeds.iterate,Nat.fold_succ]
  fin_cases j
  · have ht : Num E (fun y ↦ n y.1-(y.2.val+1)) :=
      (count.sub (Num.const 1)).eq (by intro; rw [Nat.sub_sub])
    exact ht.val
  · exact hd
  · exact hh.re
  · exact hh.im

end Squares
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
