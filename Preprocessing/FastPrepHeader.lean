import FastPrepEmit
import FastStoreHeader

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
namespace Frame
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


theorem header (h : Num W.env W.N) (r : Num W.env (fun x ↦ (W.N x).sqrt)) :
    Fields W (fun x ↦ Codec.headerFields.pack (W.N x)) := by
  have t := Scale.sizes h r (Num.const 0)
  have f := Fields.single t.grid.precision.val
  have a := (f.join (Fields.single t.grid.root.val)).join (Fields.single t.grid.grid.val)
  have b := ((Fields.single t.grid.radius.val).join
    (Fields.single t.grid.width.val)).join (Fields.single t.grid.fine)
  have c := ((Fields.single t.mid.val).join
    (Fields.single t.high.val)).join (Fields.single t.factor.val)
  exact (a.join b).join c

theorem headerLength : FixedWidth Codec.headerFields 17 := fun _ ↦ rfl

theorem HasRoot.header (hr : X.HasRoot) (loc : X.Located n (fun _ ↦ 17))
    (hn : ∀ x, X.Sound x → divisionSpace (X.N x) ≤ n x) :
    X.Saves n (fun x ↦ Codec.headerFields.pack (X.N x)) (fun _ ↦ 1) :=
  Fields.save (Frame.header (X.beforeInput n) (hr.atDirectory hn)) loc

theorem HasRoot.headerReady (hr : X.HasRoot) (loc : X.Located n (fun _ ↦ 17))
    (hn : ∀ x, X.Sound x → divisionSpace (X.N x) ≤ n x) :
    let ys := fun x ↦ Codec.headerFields.pack (X.N x)
    X.Saves n ys (fun _ ↦ 1) ∧ Codec.headerFields.view (X.after n ys).world X.N := by
  let ys := fun x ↦ Codec.headerFields.pack (X.N x)
  refine ⟨hr.header loc hn,?_⟩
  have he := (X.writtenBefore n ys).number loc.start
  have hu : Extends (X.after n ys).world
      ((X.after n ys).before (fun x ↦ n x+(ys x).length)) id :=
    includeBefore (fun x hx ↦ loc.high x ⟨hx.large,hx.room⟩)
  apply view (d := Codec.headerFields) (X.contains n ys loc.low loc.high) (hu.number he)
  obtain ⟨D,d⟩ := BSize.Family.uniform BSize.header
  exact ⟨D,fun x hx ↦ (d (X.N x) hx).width⟩

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
