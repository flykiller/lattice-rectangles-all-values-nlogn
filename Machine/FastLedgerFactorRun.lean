import FastLedgerChain

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}
namespace Factors

def span (N : ℕ) := 4*N.sqrt+1
def prepared := directory.via span

theorem limits (hn : 2^32 ≤ N) :
    0 < span N ∧ span N ≤ N ∧ span N * span N ≤ 25*N ∧
    Nat.clog 2 (span N) ≤ span N ∧ Nat.clog 2 (span N) ≤ precision N := by
  have hs : 5 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
  have he : span N ≤ 5*N.sqrt := by unfold span;omega
  have hu : span N ≤ N := he.trans
    ((Nat.mul_le_mul_right _ hs).trans (Nat.sqrt_le _))
  refine ⟨by unfold span;omega,hu,(Nat.mul_le_mul he he).trans ?_,
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le,Nat.clog_mono_right _ (hu.trans (Nat.le_add_right _ _))⟩
  nlinarith only [Nat.sqrt_le N]

theorem storage : Tapes.LinearSpace prepared := by
  refine ⟨64,?_⟩
  intro N hn
  obtain ⟨_,hu,hs,hl,_⟩ := limits hn
  change (directory.pack (span N)).length ≤ _
  rw [directorySize]
  nlinarith only [hn,hu,hs,Nat.mul_le_mul_left (span N) hl]

theorem budget (hn : 2^32 ≤ N) : time (span N) ≤ 1024*(N*precision N) := by
  obtain ⟨_,hu,hs,hl,hp⟩ := limits hn
  have hv := Nat.le_mul_of_pos_right N (precisionPos N)
  have h₁ := (Nat.mul_le_mul_left (span N) hl).trans hs
  have h₂ := Nat.mul_le_mul h₁ hp
  unfold time firstCost charge
  dsimp only
  nlinarith only [hn,hu,hs,hv,h₁,h₂]

theorem spanNum (h : Cook.Inputs W) : Num W.env (fun x ↦ span (W.N x)) :=
  ((Num.const 4).mul h.root).add (Num.const 1)

theorem prepare (h : Cook.Inputs W) : Issued.Total W prepared :=
  Issued.total (issue (spanNum h)) 1024 (fun _ hx ↦ budget hx)

theorem recipe : Arena.Recipe prepared :=
  Issued.recipe (Measured.via measured span) storage prepare

theorem loaded (h : Cook.Inputs W) (a : Tapes.Present W prepared) :
    Info W (fun x ↦ span (W.N x)) := ⟨spanNum h,a⟩

end Factors
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
