import FastPanelWireSum

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open CyclicRow.Ram.Flow.Cells CyclicRow.Ram.Flow.Cells.Calc CyclicRow.Ram.Flow.Cells.Setup
open CyclicRow.Ram.Flow.Cells.World
variable {α β : Type} {W : World α} {U : World β} {q : β → α}
variable {u v : α → Digits.Code} {f : α → VecZ} {m n h p t r' y : α → ℕ}
variable {g B H : ℕ} {a : α → Cache}

def pairCode := Codec.vec.pair Codec.vec
def coefficients := pairCode.array ((0,0),(0,0))
def rows := coefficients.array #[]
def chart := rows.array #[]
def layout : Codec Cache :=
  (Codec.points.pair chart).via (fun v ↦ (v.bank,v.panel))

theorem fetch {A : α → Chart} (hp : chart.view W A) (hi : Num W.env m)
    (hj : Num W.env n) (b : Bool) (hk : Num W.env t) :
    V W.env (fun x ↦ get (A x) (m x) (n x) b (t x)) := by
  have ha : rows.ArrayView W A := hp
  have ht : coefficients.ArrayView W (fun x ↦ (A x).getD (m x) #[]) := ha.getD hi #[]
  have hr : pairCode.ArrayView W (fun x ↦ ((A x).getD (m x) #[]).getD (n x) #[]) :=
    ht.getD hj #[]
  have hv := hr.getD hk ((0,0),(0,0))
  cases b
  · exact hv.1
  · exact hv.2

theorem pointWire {A : α → Single.Bank} (hp : Codec.points.view W A)
    (hn : Num W.env W.N) (hi : Num W.env m) (hj : Num W.env n) (ht : Shift W.env t) :
    Wire W (fun x ↦ takePoint (W.N x) (t x) (A x) (m x) (n x)) := by
  have ha : Codec.vec.ArrayView W (fun x ↦ (A x).magnitudes) := hp.1
  have hb : Codec.vec.ArrayView W (fun x ↦ (A x).rotations) := hp.2
  have hd : Num W.env (fun x ↦ grid (W.N x)) := Scale.denominator hn
  exact (Wire.frozen ht (ha.getD hi 0)).mul (Wire.frozen ht (hb.getD (hj.mod hd) 0))

end Rectangles.Analysis.Digits.Fast.Panel
