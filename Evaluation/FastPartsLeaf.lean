import FastFieldCore
import FastPartsAxis
namespace Rectangles.Analysis.Digits.Fast.Parts
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}



theorem localEq (N : ℕ) (x : Fraction) :
    Series.val (localZ N x (leafDigit N (Series.val x))) = displace N (Series.val x) := by
  let v := leafDigit N (Series.val x)
  have he : (Short.radius N:ℝ) = growthR N := radEq N
  have hr : 0 < (Short.radius N:ℝ) := by unfold Short.radius; positivity
  rw [localZ,minusEq,timesQEq,integerEq,dyadicEq,displace]
  change Series.val x * _ - unpack 1 v = (Series.val x - leafUnpack N v) / _
  apply Complex.ext <;>
    simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.intCast_re,Complex.intCast_im,Complex.div_ofReal_re,Complex.div_ofReal_im,
      mul_zero,sub_zero,unpack,leafUnpack,leafD,leafG,leafH,← he] <;>
    push_cast <;> field_simp <;> ring


theorem coordsEq (N s l : ℕ) :
    let u := Line.angle N s
    Series.val (coords N s l).1 = displace N (Nodal.leafA N u l) ∧
    Series.val (coords N s l).2 = displace N (Nodal.leafB N u) := by
  have hm : 0 < denominator N := by unfold denominator; positivity
  have he := Short.keyEq N s hm l
  rw [Int.cast_natCast] at he
  change Short.key N s (denominator N) l = Nodal.leafKey N (Line.angle N s) l at he
  simp only [coords,he,Nodal.leafKey,← axisAEq,← axisBEq,localEq,and_self]


theorem decodeEq (N l : ℕ) (p : Bool) (z : VecZ × VecZ) :
    Series.val (decodeZ N l (keepBits N) p z) = Short.decode N l p z := by
  simp only [decodeZ,plusEq,timesQEq,Single.weightEq,dyadicEq,Short.decode]
  have he : Series.val (Interp.rational 1 N.sqrt).out = 1/(N.sqrt:ℂ) := by
    apply Complex.ext <;> simp [Series.val,Interp.rational]
  cases p <;> simp [he,integerEq]



theorem leafEq (N s e : ℕ) (p : Bool) (v : Slice) :
    Series.val (leaf orders N s e (keepBits N) p v) = leafCore N s e p v := by
  simp only [leaf,sumQEq,timesQEq,decodeEq,blendZ,integerEq,Int.cast_natCast,
    powerQEq,(coordsEq N s (floorBlock (width N 2) e)).1,
    (coordsEq N s (floorBlock (width N 2) e)).2,leafCore,Fixed.blend]

end Rectangles.Analysis.Digits.Fast.Parts
