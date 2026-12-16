import FastReadCorners

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

namespace Route
open Calc Level
variable {a : α → Nodal.Address} {u : α → Box.Block}

theorem difference (t : Codec.block.view W u) (h : Codec.address.view W a) (i : ℕ) :
    V W.env (fun x ↦ (readEnds (a x) (u x) i).data) := by
  have v : (Codec.vec.plane 0).view W (fun x ↦ (u x).sums) := t.2.2
  have l : V W.env (fun x ↦ ((u x).sums.getD i #[]).getD (a x).first 0) :=
    Codec.two v (Num.const i) h.2.1 0
  have r : V W.env (fun x ↦ ((u x).sums.getD i #[]).getD (a x).stop 0) :=
    Codec.two v (Num.const i) h.2.2 0
  exact ⟨r.re.sub l.re,r.im.sub l.im⟩

theorem axes (t : Codec.block.view W u) (h : Codec.address.view W a) (k q : ℕ) :
    Planes W.env k q (fun x ↦ (collectAxes q k (a x) (u x)).data) := by
  constructor
  · intro l e i hi j hj
    simp only [poleAt,collectAxes,tabulateEq _ _ l.isLt,takeAxis,tabulateEq _ _ e.isLt,
      triangleEq _ hi (by omega : j < i+1)]
    exact difference t h (singRow q k l.val e.val i j)
  · intro l i hi j hj r hr
    simp only [regularAt,collectAxes,tabulateEq _ _ l.isLt,takeAxis,pyramidEq _ hi
      (by omega : j < i+1) (by omega : r < j+1)]
    exact difference t h (regRow q k l.val i j r)

theorem collect {N s : α → ℕ} {a b : α → Level.Header} {C : α → ChartZ}
    {T : α → Box.Store} (g : Codec.Sizes W N s) (c : Chart W.env C)
    (t : Codec.boxes.view W T) (h : Codec.header.view W a) (j : Codec.header.view W b)
    (k q : ℕ) :
    let cc := fun x ↦ oriented (N x) (s x) (C x)
    let u := fun x ↦ locate (N x) (s x) (T x) (C x) (a x) (b x)
    let z := fun x ↦ (pick (N x) (s x) (C x) (a x) (b x)).address
    Chart W.env cc ∧ Planes W.env k q (fun x ↦ (collectAxes q k (z x) (u x)).data) ∧
    Codec.tips.view W (fun x ↦ (corners (cc x) (z x) (u x)).data) := by
  obtain ⟨hc,hh,hu⟩ := locateView g c t h j
  exact ⟨hc,axes hu hh k q,cornersView hc hu hh⟩

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
