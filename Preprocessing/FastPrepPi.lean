import FastPrepArctanStep

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


theorem piInteger (h : Num (env W) n) (hs : Scale.Sized W n) :
    Z (env W) (fun x ↦ Seeds.piNum (n x)) := by
  have two := Machin.arc (b := 2) (by decide) (by decide) h hs
  have three := Machin.arc (b := 3) (by decide) (by decide) h hs
  exact (Z.const 4).mul (two.add three)

theorem piCode : Approx (env W) (fun _ ↦ Series.piCode) := by
  intro b hb
  have hi := (unitLog hb).add (Num.const 6)
  have he := piInteger hi (scaleAdd (unitScale hb) 6)
  have hv : V (env W) (fun x ↦ (Seeds.piNum (b x + 6),0)) := ⟨he,Z.const 0⟩
  exact hv.shrink (hb.add (Shift.const 12)).val

theorem piAt (h : Num (env W) n) (hs : Scale.Sized W n) :
    V (env W) (fun x ↦ Series.piCode.eval (n x)) :=
  piCode _ (shiftUnit h hs)

theorem piFields {a : ℕ → ℕ} (h : Num (env W) (fun x ↦ a (W.N x)))
    (hs : BSize.Linear a) : Frame.Values W (fun x ↦ (Codec.piAt a).pack (W.N x)) := by
  obtain ⟨D,t⟩ := hs
  exact Frame.Values.vector (piAt h ⟨D,fun x hx ↦ t (W.N x) hx⟩)

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
