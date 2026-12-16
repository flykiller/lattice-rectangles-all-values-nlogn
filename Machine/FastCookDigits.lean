import FastCookClip
import FastPanelQueryWire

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
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Safe Panel
variable {g : ℕ} {B I J : α → ℕ}

def bankBits (g N : ℕ) := Panel.storedBits N g
def panelBits (g N : ℕ) := Panel.coarseScale N g (bankBits g N)
def windowBits (g N : ℕ) := Panel.weightBits N (terms g) (panelBits g N)

theorem bankLinear (g : ℕ) : BSize.Linear (bankBits g) :=
  ⟨_,fun N _ => Panel.storedWidth N g⟩

theorem panelLinear (g : ℕ) : BSize.Linear (panelBits g) := by
  obtain ⟨k,hk⟩ := bankLinear g
  refine ⟨k+originWidth g,fun N hn => ?_⟩
  rw [Nat.add_mul]
  exact (Panel.scaleLinear N g _).trans (Nat.add_le_add_right (hk N hn) _)

theorem windowLinear (g : ℕ) : BSize.Linear (windowBits g) := by
  obtain ⟨k,hk⟩ := panelLinear g
  refine ⟨k+(terms g+2)+12,fun N hn => ?_⟩
  rw [Nat.add_mul,Nat.add_mul]
  exact (Panel.bitWeights N _ _).trans
    (Nat.add_le_add (Nat.add_le_add_right (hk N hn) _) (Nat.le_mul_of_pos_right _ (precisionPos N)))

namespace Inputs
variable (h : Cook.Inputs W)
include h

theorem bankDigits (g : ℕ) : Num W.env (fun x ↦ bankBits g (W.N x)) := by
  have hw := ((Num.const g).mul h.digits).add (Num.const 2)
  have he := Scale.extraOf (((h.cap g).add (Num.const 1)).add (Num.const 1))
  exact ((((hw.add (Num.const (Digits.extra (shorter g)))).add he).add
    (Num.const (4*shorter g))).add (Num.const 9))

theorem coarseDigits (g : ℕ) : Num W.env (fun x ↦ panelBits g (W.N x)) := by
  have ht := (h.bankDigits g).add (Num.const (Digits.extra (terms g)))
  have ha := Scale.extraOf (((Num.const (2^terms g)).add (h.amplitude g)).add (Num.const 1))
  have hb := Scale.extraOf (((h.amplitude g).add (Num.const 1)).add (Num.const 1))
  exact ((ht.add ha).add hb).add (Num.const 2)

theorem weightDigits (g : ℕ) : Num W.env (fun x ↦ windowBits g (W.N x)) := by
  have hl := (h.coarseDigits g).add (Scale.extraOf h.root)
  have hm := (h.root.add (Num.const 1)).pow (terms g+1)
  have he := Scale.extraOf ((hm.add (Num.const (1*1))).add (Num.const 1))
  exact (hl.add he).add (Num.const (Digits.extra (1+1+1)))

theorem windowParams (g : ℕ) : Weights.Params W (windowBits g) :=
  ⟨h,h.weightDigits g,windowLinear g⟩

theorem stages : Num W.env (fun x ↦ MainFFT.stages (W.N x)) :=
  (Num.const 2).add (Scale.ceilLog h.input)

theorem fftDigits : Num W.env (fun x ↦ MainFFT.bits (W.N x)) :=
  (((Num.const 2).mul h.stages).add ((((Num.const 12).mul h.digits).add (Num.const 178)).add
    (Num.const 1))).add (h.digits.add (Num.const 9))

theorem groups : Weights.Params W Spread.TwoPass.groupBits := by
  refine ⟨h,h.fftDigits.add (((Num.const 2).mul h.digits).add (Num.const 6)),?_⟩
  refine ⟨215,fun N _ => ?_⟩
  have := precisionPos N
  have hh := (MainFFT.widthBound N).2.1
  unfold Spread.TwoPass.groupBits Spread.TwoPass.groupGuard
  omega

end Inputs
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
