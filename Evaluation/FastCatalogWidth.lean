import FastBatchSpec
import FastCatalogBoxWidth
import FastCatalogBits
import FastCatalogBank
namespace Rectangles.Analysis.Digits.Fast.Catalogue
open Line Line.Fixed Safe Far Finset
open Nodal (orders)
open Series (Fraction asC)
open Parts (plus plusEq timesQ timesQEq minus minusEq integer integerEq dyadic dyadicEq powerQ powerQEq)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k m q : ℕ}







theorem sampleWidthEq (N : ℕ) : sampleWidth orders N = Regular.sampleBits N := by
  rw [Regular.sampleBits,Nodal.needBits, ← Line.radEq N,sampleWidth]
  congr 1
  rw [← Nat.ceil_natCast (R:=ℝ) ((2*Short.radius N)^orders*orders)]
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,show Short.radius N = Line.rad N by rfl]

theorem rowWidthEq (N : ℕ) : rowWidth orders N = Words.rowBits N := by
  have he : ⌈(2:ℝ)*orders⌉₊ = 2*orders := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using Nat.ceil_natCast (R:=ℝ) (2*orders)
  rw [Words.rowBits,Words.rowGain,he]
  rfl

