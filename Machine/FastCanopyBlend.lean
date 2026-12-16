import FastCanopyMultiplier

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
namespace Canopy
open Ledger Ledger.Strand Safe
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Active
open Panel
variable {g : ℕ} {S J : α → ℕ}
variable {u v : α → Digits.Code}

theorem count (h : Cook.Inputs W) (hj : Num W.env J) :
    Num W.env (fun x ↦ Cached.rightSize (W.N x).sqrt (J x)) :=
  (((hj.sub (Num.const 1)).div (Num.const 2)).add (Num.const 1)).sub
    ((Num.const 1).max (hj.sub h.root))

theorem blend {D : α → Bool → Digits.Code} {X Y : α → Bool → Bool → Digits.Code}
    (h : Cook.Inputs W) (hj : Num W.env J)
    (hd : ∀ b, Wire W (fun x ↦ D x b)) (hx : ∀ b c, Wire W (fun x ↦ X x b c))
    (hy : ∀ b c, Wire W (fun x ↦ Y x b c)) (b : Bool) :
    Wire W (fun x ↦ Signal.blendCode (W.N x).sqrt (J x) (D x) (X x) (Y x) b) := by
  have v := Wire.num hj
  have t := Wire.num h.root
  have u := Wire.num ((Num.const 2).mul h.root)
  cases b
  · exact (hd false).mul (((hx false false).sub (Wire.num (count h hj))).sub (hy false false))
  · have l := (hd true).mul ((v.mul (hx false false)).sub (t.mul (hx false true)))
    have r := ((v.mul (hy true false)).sub (u.mul (hy true true))).sub (v.mul (hx true false))
    exact l.add ((hd false).mul (r.add (t.mul (hx true true))))

theorem packed (a : Wire W u) (b : Wire W v) :
    Wire W (fun x ↦ Signal.joinChannels (u x) (v x)) := by
  have he : Wire W (fun x ↦ Signal.quarterTurn (v x)) := by
    refine ⟨b.bound,?_⟩
    intro t ht
    have hg := b.eval t ht
    exact ⟨hg.im.neg,hg.re⟩
  exact a.add he

attribute [local irreducible] RadialNode.prepare matrixBits Catalogue.columns Catalogue.bitsQ

theorem signal (h : Cook.Inputs W) (a : Fine.Ready W g) (z : Tapes.Present W Assembly.whole)
    (hs : Num W.env S) (hj : Num W.env J) :
    Wire W (fun x ↦ Signal.sampleTerm (W.N x) g (Signal.tables (W.N x) g) (S x) (J x)) := by
  have he := blend (D:=fun x ↦ Signal.multiplierAt (W.N x) g (Fine.cache (W.N x) g) (S x) (J x))
    (X:=fun x ↦ Lookup.left (W.N x) (S x) (J x))
    (Y:=fun x ↦ Lookup.right (W.N x) (S x) (J x)) h hj
    (multiplier h a hs hj) (Lookup.first h z hs hj) (Lookup.second h z hs hj)
  exact packed (he false) (he true)

end Active
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
