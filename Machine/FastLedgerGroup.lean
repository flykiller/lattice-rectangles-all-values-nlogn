import FastLedgerCombineRun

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

open Combine
/-- Build all residue permutations from the input. Every later phase can
    address this read-only directory using the modulus and one index. -/
theorem tablesReady :
    Arena.Recipe Combine.prepared ∧
    ∀ {α : Type} {W : World α}, Cook.Inputs W → Tapes.Present W Combine.prepared →
      Combine.Data W (fun x ↦ Factors.span (W.N x)) := ⟨Combine.recipe,Combine.loaded⟩

theorem coordinates (hk : 0 < k) :
    (Mixed.radix hk).shape.dims = Combine.dims k ∧
    Combine.count k = k.totient ∧
    (∀ i < k, ¬ i.Coprime k → Combine.index k i = k.totient) ∧
    (∀ u : Poles.U k, Combine.index k (val u) = Mixed.index (Mixed.tables hk) u) ∧
    ∀ i : Ix (Mixed.radix hk).shape, Combine.decode k i.val = val (Mixed.read (Mixed.tables hk) i.val) ∧
      dual k i.val = val ((Mixed.read (Mixed.tables hk) i.val)⁻¹) :=
  ⟨Combine.shape hk,Combine.card hk,fun _ _ h ↦ (failed hk h).trans (Combine.card hk),
    Combine.atUnit hk,fun i ↦ ⟨reverseEq hk i,dualEq hk i⟩⟩

end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
