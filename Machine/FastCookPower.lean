import FastCookStep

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
open Panel Panel.Ladder Line.ZTransform
namespace Power
variable {b h r : ℕ} {u : Digits.Code} {z : ℂ}
variable {f : α → Digits.Code} {B : α → ℕ}

theorem run (hb : Shift (env W) B) (hn : Num (env W) n) (hf : Generator W f)
    (hu : ∀ x, 2^32 ≤ W.N x → ∃ z, Good (f x) z ∧ ‖z‖ ≤ 1) :
    V (env W) (fun x ↦ (Ladder.raise (f x) (n x)).eval (B x)) := by
  obtain ⟨D,hD⟩ := scaleAdd (unitScale (initialShift hb hn)) 6
  have hw : ∀ x, 2^32 ≤ W.N x → ∀ i ≤ steps n x, ∀ j,
      Width.Small (D*precision (W.N x)) (row B f n x i j) := by
    intro x hx i hi j
    obtain ⟨z,hz,hc⟩ := hu x hx
    exact (sizes hz hc hi (B x) j).up (hD x hx)
  have he := SeriesWork.iterate (S := row B f n) (bitCost hn) (fun _ _ => rfl)
    ⟨D,hw⟩ (start hb hn hf) (next B f n)
  have hv : V (env W) (fun x ↦ digitAt (B x) (f x) (n x) (Ladder.bits (n x))) := ⟨he 7,he 8⟩
  exact hv.eq (fun x ↦ final _ _ _)

theorem generate (hf : Generator W f)
    (hu : ∀ x, 2^32 ≤ W.N x → ∃ z, Good (f x) z ∧ ‖z‖ ≤ 1)
    (hn : Num (env W) n) : Generator W (fun x ↦ Ladder.raise (f x) (n x)) :=
  ⟨Num.const 1,fun _ hb => run hb hn hf hu⟩

end Power
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
