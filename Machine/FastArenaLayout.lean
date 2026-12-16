import FastSpaceGoal

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc World SeriesWork Cells.Setup.Frame
namespace Arena
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}


def start (N : ℕ) := divisionSpace N
def endAt (e : Codec ℕ) (N : ℕ) := start N + (e.pack N).length

theorem separation (hn : 2^32 ≤ N) :
    20 ≤ N ∧ N+2+N = tableSpace N ∧
    tableSpace N + 2*radix (digitBits N) ≤ base N ∧
    base N+2 < start N ∧ start N = 3*N+2 :=
  ⟨by omega,by unfold tableSpace; omega,baseRoom hn,Relocate.gap hn le_rfl,rfl⟩

theorem protectedWrite (hn : 2^32 ≤ N) (h : ArithmeticTables m N (digitBits N) M)
    (hi : start N ≤ i) (x : Word w) :
    ArithmeticTables m N (digitBits N) (Function.update M i x) ∧
    (Function.update M i x) (base N) = M (base N) := by
  have := (separation hn).2.2.2.1
  exact ⟨writeHigh hn h (by omega) _,Function.update_of_ne (by omega) _ _⟩

theorem endBound (h : Tapes.Bound e) :
    ∃ K : ℕ, ∀ N, 2^32 ≤ N → endAt e N + 9 ≤ K*(N+1) := by
  obtain ⟨k,hk⟩ := h.memory
  refine ⟨11+k,fun N hn => ?_⟩
  have := hk N hn
  unfold endAt start divisionSpace
  rw [Nat.mul_add,Nat.add_mul]
  omega

def Room (X : Frame α) (e : Codec ℕ) :=
  ∀ x, X.Sound x → endAt e (X.N x) ≤ X.space x

theorem Room.position (h : Room X e) :
    X.Located (fun x ↦ start (X.N x)) (fun x ↦ (e.pack (X.N x)).length) :=
  ⟨fun x hx ↦ by have := (separation hx.large).2.2.2.1; omega,
    h,((Num.const 3).mul (X.beforeInput _)).add (Num.const 2)⟩

end Arena
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
