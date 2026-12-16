import FastLedgerAccess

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
namespace Spectrum
open Line.ZTransform

variable {R : α → Job}

theorem mix {u v w : α → VecZ} (hd : Shift W.env t)
    (hu : V W.env u) (hv : V W.env v) (hw : V W.env w) :
    V W.env (fun x ↦ ZTransform.shrink (2^t x)
      (mac (2^t x) (u x) (v x) (w x))) := by
  have hp := hv.mul hw
  exact V.shrink ⟨(hd.val.mul hu.re).add hp.re,(hd.val.mul hu.im).add hp.im⟩ hd.val

theorem Access.next (h : Access W R) (hj : Num W.env p) (hl : ∀ x, p x < (R x).depth)
    (ha : Packed W Codec.vecList (fun x ↦ (R x).level (p x)))
    (hi : Num W.env n) (hb : ∀ x, n x < (R x).length) :
    V W.env (fun x ↦ load ((R x).level (p x+1)) (n x)) := by
  have hs := h.stride (hj.add (Num.const 1))
  have hf := hi.div hs
  have hk := hf.mod (h.power hj (fun x ↦ (hl x).le))
  have hm := (h.stride hj).mul hk
  have hm' := hi.mod hs
  have hv : Codec.vec.ArrayView W (fun x ↦ (R x).level (p x)) := ha.view
  have get {i : α → ℕ} (ht : Num W.env i) :
      V W.env (fun x ↦ load ((R x).level (p x)) (i x)) := hv.getD ht 0
  have hr := h.root (q:=id) ⟨fun _ ↦ rfl,fun a ↦ a⟩ (hs.mul hf)
    (fun x ↦ (Nat.mul_div_le ..).trans_lt (hb x))
  exact (mix h.bits (get (hm'.add hm)) hr (get ((hm'.add hs).add hm))).eq
    (fun x ↦ (Job.butterfly (hl x) (hb x)).symm)

theorem Access.step (h : Access W R) (hj : Num W.env p) (hl : ∀ x, p x < (R x).depth)
    (ha : Packed W Codec.vecList (fun x ↦ (R x).level (p x))) :
    Writer W (fun x ↦ Codec.vecList.pack ((R x).level (p x+1)))
      (fun x ↦ 4*(R x).length+1) := by
  refine vectorWrite h.length (fun x ↦ Job.count ..) ?_
  intro β U q i v hi hb
  exact (h.extend v).next (v.number hj) (fun y ↦ hl (q y)) (ha.extend v) hi hb

end Spectrum
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
