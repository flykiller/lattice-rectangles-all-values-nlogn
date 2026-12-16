import FastExactScatter

namespace Rectangles.Analysis.Digits.Fast.Exact
open Line Line.Fixed Safe Finset Far Line.ZTransform
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open Spread Spread.TwoPass
open scoped Classical

open Poles Machine Tensor

def Axis (N d e : ℕ) (ord w : Bool) (hp : 0 < e) :=
    let r := (shelf (Memo.build N) N ord w).getD d empty
    let A := Tensor.total (fun i : U e => atKey r (d/e * (i⁻¹ : U e).val.val))
    let B := Tensor.total (fun i : U e => Machine.kernel (coeffs N ord w) i)
    let s := (Mixed.radix hp).shape
    let H := batchBits N + Digits.extra (Tensor.guard s A B)
    let M := H+120*(precision N+3)+240
    M ≤ 316*precision N+1354 ∧ Tensor.fits H M s (A+1) ∧ Tensor.fits H M s (B+1) ∧
      Tensor.fits H M s (Tensor.grow s (A+1)*Tensor.grow s (B+1)+1)

def GroupWidths (N : ℕ) :=
  ∀ d ∈ Ico 1 (4*N.sqrt), ∀ e ∈ divisors d, ∀ (ord w : Bool) (hp : 0 < e), Axis N d e ord w hp

theorem groupWidths (hn : 2^32 ≤ N) : GroupWidths N :=
  fun _ hd _ he ord w hp => Tensor.internalWidth (by omega) hd he ord w hp

structure SourceWidths (N : ℕ) : Prop where
  axes : GroupWidths N
  samples : ∀ w, ∀ u ∈ Spread.sources N, Fixed.fits (35*precision N+473) (row N w u)
  addresses : ∀ w, ∀ u ∈ Spread.sources N,
    let a := Transfer.packet N (row N w) u
    0 < a.d ∧ a.d ≤ 4*N ∧ 0 ≤ a.a ∧ a.a ≤ 64*(N:ℤ)^2

theorem sourceWidths (hn : 2^32 ≤ N) : SourceWidths N :=
  ⟨groupWidths hn,fun w _ hu => packetWidth hn w hu,fun w _ hu => positionWidth hn w hu⟩

end Rectangles.Analysis.Digits.Fast.Exact
