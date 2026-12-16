import FastReaderCore

namespace Rectangles.Analysis.Digits.Fast.TransferWidth
open Level Transfer
variable {b c : ℕ}

def BankOK (b : ℕ) (T : BankZ) := ∀ i j, PileOK b ((T.getD i #[]).getD j [])

theorem PileOK.up {x : Pile} (h : PileOK b x) (hb : b ≤ c) : PileOK c x :=
  fun a ha i => (h a ha i).up hb

end Rectangles.Analysis.Digits.Fast.TransferWidth
