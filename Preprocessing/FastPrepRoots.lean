import FastPrepFinite

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 95000

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


variable {d : α → ℕ} {u' v' : α → Digits.Code} {z : α → ℂ}
open Line.ZTransform


open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt


theorem rootValue (h : Shift (env W) n) (i : Fin k) :
    V (env W) (fun x ↦ (Interp.roots k (n x))[i.val]'i.isLt) := by
  have t := phase (W := W) (Num.const k) (Num.const i.val)
    (fun _ ↦ Nat.zero_lt_of_lt i.isLt)
  apply ((t.inv (Num.const 1)).eval _ h).eq
  intro x
  simp only [Interp.roots,Vector.getElem_ofFn]

theorem rootsAt {b : ℕ → ℕ} (h : Shift (env W) (fun x ↦ b (W.N x))) :
    Frame.Values W (fun x ↦ (Codec.rootsAt b).pack (W.N x)) := by
  exact Frame.Values.column (v := fun x (i : Fin orders) ↦
    (Interp.roots orders (b (W.N x)))[i.val]'i.isLt) (fun i ↦ rootValue h i)

theorem commonShift (h : Shift (env W) n) : Shift (env W) (fun x ↦ commonBits (n x)) :=
  (h.add (Shift.const (extra (2*4+1+1)))).add (Shift.const (extra (2+4+1)))

theorem basisAt {b : ℕ → ℕ} (h : Shift (env W) (fun x ↦ b (W.N x))) :
    Frame.Values W (fun x ↦ (Codec.basisAt b).pack (W.N x)) :=
  (rootsAt h).join (Frame.Values.vector (piCode _ (commonShift h)))

theorem centerShift (h : Shift (env W) n) (hg : Num (env W) p) :
    Shift (env W) (fun x ↦ Center.piBits (p x) (n x)) := by
  have a := extraShift ((hg.add hg).add (Num.const 1))
  have b := extraShift ((hg.add (Num.const 1)).add (Num.const 1))
  exact ((((h.add (Shift.const 2)).add a).add b).add (Shift.const (extra 2))).add
    (Shift.const (extra (2+4+1)))

theorem centerAt {b : ℕ → ℕ} (h : Shift (env W) (fun x ↦ b (W.N x))) (hn : Num W.env W.N) :
    Frame.Values W (fun x ↦ (Codec.centerAt b).pack (W.N x)) :=
  (Scale.centerScales hn).computed.join
    (Frame.Values.vector (piCode _ (centerShift h (number (Scale.centerSize hn)))))

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
