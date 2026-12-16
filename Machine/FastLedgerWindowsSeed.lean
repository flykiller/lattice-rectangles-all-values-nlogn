import FastLedgerWindowsRun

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

def seed (N H : ℕ) := (WindowDigits.sine N H,lastLine N H)

def seedCode := Codec.signed.pair lines

theorem seedMeasure : Measured seedCode := Measured.pair measure _

theorem seedLength (N H : ℕ) : (seedCode.pack (seed N H)).length = 12*N.sqrt+7 := by
  change (World.join [_] (lines.pack (lastLine N H))).length = _
  rw [World.join,List.length_cons,List.length_append,length]
  simp only [List.length_cons,List.length_nil]
  omega

theorem Params.trig (h : Params W H) :
    Issued W (fun x ↦ Codec.signed.pack (WindowDigits.sine (W.N x) (H x)))
      (fun x ↦ precision (W.N x)) := by
  have t := sineAt h.ctx (B:=H) (scalar h.height.unit.val)
  refine ⟨(Frame.Values.single t).writer.emit,?_⟩
  obtain ⟨d,hd⟩ := Estimate.size (h.height.power.add (Num.const 1))
  refine ⟨d,fun x hx ↦ Enclosed.single (z:=WindowDigits.sine (W.N x) (H x))
    ((trigSize (by omega) _).trans (hd x hx)) ?_⟩
  exact Nat.one_le_pow _ _ (by decide)

theorem Params.prepare (h : Params W H) :
    Issued W (fun x ↦ seedCode.pack (seed (W.N x) (H x)))
      (fun x ↦ precision (W.N x)+40*W.N x+1) := by
  apply Issued.next (F:=Codec.signed) (f:=fun x ↦ WindowDigits.sine (W.N x) (H x))
    (ys:=fun x ↦ lines.pack (lastLine (W.N x) (H x))) (r:=fun x ↦ 40*W.N x)
    h.trig FixedWidth.signed.measured
  intro β U q v s'
  have he : Z U.env (fun y ↦ WindowDigits.sine (U.N y) (H (q y))) :=
    (s'.eq (fun y ↦ by rw [v.size])).view
  have gr := (h.extend v).run he
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at gr
  exact gr

end Windows
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
