import FastPrepLaunch

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

/-- Persistent variables fit between the end of the auxiliary arithmetic
    tables and the directory. Query scratch memory is entirely below N. -/
def base (N : ℕ) := tableSpace N + N/2

theorem baseRoom (hn : 2^32 ≤ N) :
    tableSpace N + 2*radix (digitBits N) ≤ base N := by
  have hh := (sizes hn (a := 1) (by decide)).2.2.1
  unfold base
  by_cases he : 4 ≤ radix (digitBits N)
  · have := (Nat.mul_le_mul_right _ he).trans hh
    omega
  · omega

theorem baseAbove (N : ℕ) : N ≤ base N := by unfold base tableSpace; omega

theorem baseBelow (N : ℕ) : base N + N/2 ≤ divisionSpace N := by
  unfold base divisionSpace tableSpace
  omega

theorem protectedArea (hn : 2^32 ≤ N) (h : ArithmeticTables m N (digitBits N) M)
    (hu : ∀ i, N ≤ i → i < base N → T i = M i) :
    ArithmeticTables m N (digitBits N) T := by
  have hr := baseRoom hn
  have hh := (sizes hn (a := 1) (by decide)).2.2.1
  unfold tableSpace at hr
  refine ⟨⟨⟨h.products.table.fits,h.products.table.room,?_⟩,?_,?_⟩,⟨?_,?_⟩,h.room⟩
  · intro j hj k hk
    have := indexLt hj hk
    rw [hu _ (by omega) (by omega),h.products.table.read j hj k hk]
  · rw [hu _ le_rfl (by omega),h.products.shift]
  · rw [hu _ (by omega) (by omega),h.products.mask]
  · intro j hj
    rw [hu _ (by unfold tableSpace; omega) (by unfold tableSpace; omega),h.extra.length j hj]
  · intro j hj hk
    change j < 2*radix (digitBits N) at hk
    exact (hu _ (by unfold tableSpace; omega) (by unfold tableSpace; omega)).trans
      (h.extra.seed j hj hk)

theorem writeHigh (hn : 2^32 ≤ N) (h : ArithmeticTables m N (digitBits N) M)
    (hi : base N ≤ i) (x : Word w) : ArithmeticTables m N (digitBits N) (Function.update M i x) :=
  protectedArea hn h (fun _ _ _ ↦ Function.update_of_ne (by omega) _ _)
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
