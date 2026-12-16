import FastCanopyExtract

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
namespace Plane
variable {g r : ℕ} {u : ℕ → ℕ}

abbrev Body := ℕ → ℕ → ℕ → Bool → ℕ → VecZ

def plane (u : ℕ → ℕ) (r : ℕ) (f : Body) := Panel.chart.via
  (fun N ↦ Panel.write N (u N) r (f N))

def span (u : ℕ → ℕ) (N : ℕ) := Panel.side N (u N)
def breadth (u : ℕ → ℕ) (N : ℕ) := Panel.cols N (u N)
def width (r : ℕ) := Mesh.factor r 5 * (Panel.siteFactor 0 * 2)
def fee (r : ℕ) := Mesh.factor r 3 * (Panel.siteFactor 0 * 2)
def price (N : ℕ) := precision N + precision N + 1

def Small (u : ℕ → ℕ) := ∀ N, 2^32 ≤ N → span u N * breadth u N ≤ Panel.siteFactor 0 * 2 * N

theorem coarse : Small Panel.coarse := by
  intro N hn
  have hc := Panel.coarseBound N 0
  rw [pow_zero,mul_one] at hc
  rw [Nat.mul_assoc (Panel.siteFactor 0) 2 N]
  exact ((Nat.le_mul_of_pos_right _ (Nat.sqrt_pos.mpr (by omega : 0 < N))).trans hc).trans
    (Nat.mul_le_mul_left _ (by omega))

theorem fine : Small Panel.fine := by
  intro N hn
  have hc := Panel.fineBound N 0
  rw [pow_zero,mul_one] at hc
  rw [Nat.mul_assoc (Panel.siteFactor 0) 2 N]
  exact hc.trans (Nat.mul_le_mul_left _ (by omega))

variable {f : Body}

theorem measure (u : ℕ → ℕ) (r : ℕ) (f : Body) : Measured (plane u r f) :=
  Measured.via (Mesh.measure (Measured.pair FixedWidth.vec.measured Codec.vec) ((0,0),(0,0))) _

theorem room (h : Small u) (r : ℕ) (f : Body) : Tapes.LinearSpace (plane u r f) := by
  refine ⟨width r,?_⟩
  intro N hn
  have he := Mesh.size (m:=span u N) (a:=breadth u N) (k:=r) (E:=Panel.pairCode) (z:=((0,0),(0,0)))
    (f:=fun i j k ↦ Line.both fun b ↦ f N i j b k)
    (L:=5) (fun _ _ _ ↦ le_rfl)
  exact he.trans (Mesh.budget (Panel.sidePos ..) (Panel.colsPos ..) (by decide : 0 < 1)
    (by decide : 5 ≤ 5*1) (by rw [Nat.mul_one];exact h N hn))

theorem time (h : Small u) (r : ℕ) (hn : 2^32 ≤ N) :
    Mesh.cost (span u N) (breadth u N) r (price N) ≤ fee r * (N*precision N) := by
  refine Mesh.budget (Panel.sidePos ..) (Panel.colsPos ..) (precisionPos N) (by
    unfold price;have := precisionPos N;omega : price N ≤ 3 * precision N) ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (h N hn)

theorem write (h : Small u) (hn : Num W.env (fun x ↦ span u (W.N x)))
    (hp : Num W.env (fun x ↦ breadth u (W.N x)))
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i j k : β → ℕ}, Extends U W q →
      Num U.env i → Num U.env j → Num U.env k → (∀ y, i y < span u (U.N y)) →
      (∀ y, j y < breadth u (U.N y)) → (∀ y, k y < r) → ∀ b,
      V (SeriesWork.env U) (fun y ↦ f (U.N y) (i y) (j y) b (k y))) :
    Issued.Total W (plane u r f) := by
  refine Issued.total (t:=fun x ↦ Mesh.cost (span u (W.N x)) (breadth u (W.N x)) r (price (W.N x)))
    ?_ (fee r) (fun _ hx ↦ time h r hx)
  refine Mesh.issue (E:=Panel.pairCode) (z:=((0,0),(0,0))) (k:=r)
    (f:=fun x i j k ↦ Line.both fun b ↦ f (W.N x) i j b k)
    (t:=fun x ↦ price (W.N x)) (Measured.pair FixedWidth.vec.measured _) hn hp ?_
  intro β U q i j k v hi hj hk hu hv hw
  have ht (b : Bool) := Issued.vec (step v hi hj hk
    (fun y ↦ by rw [v.size]; exact hu y) (fun y ↦ by rw [v.size]; exact hv y) hw b)
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at ht
  exact Issued.pair FixedWidth.vec.measured (ht false) (ht true)

end Plane
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
