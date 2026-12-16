import FastStoreScale

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N i j k : ℕ} 

namespace Cells.World
open Line Line.Fixed RegularCount Tensor
variable {α β γ : Type} {d : Codec α} {e : Codec β} {v : α} {u : β}
variable {L R B C : ℕ}

namespace BSize
open Codec

theorem levelWidth (i : ℕ) (hi : i ≤ 5) : LogWidth (fun N ↦ Level.width N i) := by
  refine ⟨1,fun N _ ↦ ?_⟩
  have hh : Nat.clog 2 N.sqrt ≤ precision N :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (sqrtFits le_rfl)
  have := Nat.mul_le_mul hi hh
  rw [Nat.one_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega : i*Nat.clog 2 N.sqrt/5 ≤ precision N)

theorem scale : LogWidth Codec.factor := by
  refine ⟨1,fun N _ ↦ ?_⟩
  have hp := precisionPos N
  rw [Nat.one_mul]
  exact Nat.pow_le_pow_right (by decide)
    (by omega : precision N/60 ≤ precision N)

theorem header : Record headerFields := by
  have t : Record gridFields :=
    (((natural LogWidth.bitCount).both (natural LogWidth.root)).both
      (natural LogWidth.denominatorSize)).both
      (((natural LogWidth.radius).both (natural (levelWidth 2 (by decide)))).both
        (Linear.unit (a:=Box.bits) ⟨10,fun N hn ↦
          (CoordData.boxBits (largeGrid hn)).trans_eq (by rw [← Nat.mul_assoc])⟩))
  exact t.both (((natural (levelWidth 3 (by decide))).both
    (natural (levelWidth 4 (by decide)))).both (natural scale))

theorem point : Record pointFields := by
  have h : Linear (fun N ↦ Single.bits N.sqrt (coeffBits N+7)) :=
    (Linear.coeff.add (Linear.fixed 7)).add
      (Linear.extraOf (LogWidth.root.add (LogWidth.fixed 1)))
  have two := (LogWidth.fixed 2).mul identity
  exact (h.unit.both (Linear.extraOf (((LogWidth.fixed 1).add two).add (LogWidth.fixed 1))).unit).both
    ((Linear.extraOf ((((LogWidth.fixed 1).mul two).add two).add (LogWidth.fixed 1))).unit.both
      (Linear.extraOf (((LogWidth.fixed 2).mul two).mul two)).unit)

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
