import FastPrepRegion

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

def put (i j : ℕ) : Fragment where
  code _ _ := loadAt 0 i ⋆ₘ loadAt 2 j ⋆ₘ .write 0 2
  cost _ _ := i+3+(j+3+1)
  length _ _ _ := by rw [Code.len,Code.len,loadAtLen,loadAtLen,Code.len]
  cubic _ := Cubic.const _

theorem putSpec (hn : 2^32 ≤ N) (h : Ready m N s M)
    (hi : i < N) (hj : j < N) (hk : base N ≤ k) (hm : k < m)
    (he : M i = (k:Word w)) :
    (put i j).Works a c m N s M (fun T ↦ T = Function.update M k (M j)) := by
  have hw := h.tables.room.fits
  let r := set (scratch s i) 0 (M i)
  let t := set (scratch r j) 2 (M j)
  have h₁ := loadAtSpec s M 0 (hi.trans h.space) hw
  have h₂ := loadAtSpec r M 2 (hj.trans h.space) hw
  have hx : (t 0).val = k := by
    change (M i).val = k
    rw [he,valNat (hm.trans_le hw)]
  have hu := Run.write (m := m) t M 0 2 (hx.trans_lt hm)
  rw [hx] at hu
  exact ⟨_,_,_,h₁.seq (h₂.seq hu),le_rfl,⟨⟨h.regs.shift,h.regs.mask,h.regs.base⟩,
    writeHigh hn h.tables hk _⟩,rfl⟩
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
