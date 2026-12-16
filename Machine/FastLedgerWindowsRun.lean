import FastLedgerWindowsRow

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
namespace Windows
open Strand
variable {b H I J : α → ℕ} {a' b' d' e' r l : ℕ}
open Cook.Weights WindowDigits

def lastLine (N H : ℕ) :=
  (N.sqrt-1,lineAt N H (N.sqrt-1),lineAt N H (N.sqrt-1))

def lines := Layers.bundle lineCode

theorem measure : Measured lines :=
  Layers.measure (F:=lineCode) (Measured.array fixed.measured (0,0))

theorem length (N H : ℕ) : (lines.pack (lastLine N H)).length = 12*N.sqrt+5 := by
  rw [lines,lastLine,Layers.bundleWidth,lineLength,arrLen]
  omega

namespace Params

theorem compact (h : Params W H) : ∃ c, ∀ x, 2^32 ≤ W.N x →
    ∀ j ≤ (W.N x).sqrt-1, Enclosed (2^(c*precision (W.N x)))
      (lineCode.pack (lineAt (W.N x) (H x) j)) := by
  have hb := h.height.power.add (Num.const 2)
  have he := h.root.mul ((hb.add hb).add (Num.const 1))
  obtain ⟨c,hc⟩ := Estimate.size (((h.root.add he).add he).add (Num.const 1))
  refine ⟨c,fun x hx j _ ↦ Enclosed.up ?_ (hc x hx)⟩
  exact Enclosed.tab (d:=Cook.Weights.cells) (f:=fun k : Fin (W.N x).sqrt ↦ cell (W.N x) (H x) j k.val)
    (fun k ↦ cellBound (by omega) k.isLt _ _) le_rfl

theorem plan (h : Params W H) (hs : Z W.env (fun x ↦ WindowDigits.sine (W.N x) (H x))) :
    Layers.Plan W lineCode (fun x ↦ (W.N x).sqrt-1)
      (fun x ↦ lineAt (W.N x) (H x)) (fun x _ ↦ price (W.N x)) := by
  refine ⟨h.root.sub (Num.const 1),h.initial.length,fun x i _ ↦ by rw [lineLength,lineLength],h.compact,?_⟩
  intro β U q i v _ _ hr
  have rr : Packed U lineCode (fun y ↦ lineAt (U.N y) (H (q y)) (i y)) :=
    hr.eq (fun y ↦ by rw [v.size])
  have hw := updateRow (h.extend v) ((v.scalar hs).eq (fun y ↦ by rw [v.size])) rr
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at hw
  exact hw.emit

theorem run (h : Params W H) (hs : Z W.env (fun x ↦ WindowDigits.sine (W.N x) (H x))) :
    Issued W (fun x ↦ lines.pack (lastLine (W.N x) (H x))) (fun x ↦ 40*W.N x) := by
  have hpl := h.plan hs
  have hw := hpl.uniform h.initial.emit
  refine ⟨hw.emit.bound ?_,?_⟩
  · intro x hn
    rw [lineLength,arrLen,price,Cook.Weights.Params.price]
    apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
    have h₁ := Nat.sqrt_le (W.N x)
    have h₂ := Nat.sqrt_le_self (W.N x)
    nlinarith
  · have hr : Limited W (fun x ↦ lineCode.pack (lineAt (W.N x) (H x) ((W.N x).sqrt-1))) := by
      obtain ⟨c,hc⟩ := h.compact
      exact ⟨c,fun x hx ↦ hc x hx _ le_rfl⟩
    exact Spectrum.mergeBound (Group.smallNatWord hpl.count (fun _ ↦ le_rfl)) (Spectrum.mergeBound hr hr)

end Params
end Windows
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
