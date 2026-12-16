import FastFieldCore
import FastPartsLeaf
namespace Rectangles.Analysis.Digits.Fast.Parts
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}




noncomputable def pending (N s : ℕ) (w p : Bool) : Option NearPacket → ℂ
  | none => 0
  | some v => bulk N s w p v

theorem farEq (N s k : ℕ) (w p : Bool) (x : Option SmallPart) :
    Series.val (far N k x) + pending N s w p (boxes x) = core N s k w p x := by
  cases x with
  | none => simp [far,boxes,pending,core,integerEq]
  | some v =>
    have he : Short.modulus N = (denominator N:ℤ) := by simp [Short.modulus,denominator]
    simp only [far,boxes,pending,core,Transfer.ratioEq,he,Int.cast_natCast,Nat.cast_pow]



noncomputable def residual (N s : ℕ) (w p : Bool) (z : Side) :=
  pending N s w p z.high + pending N s w p z.mid + pending N s w p z.low

def sideLimit (n N s m : ℕ) (p : Bool) : Single.Output → ℕ
  | none => 0
  | some (_,x,y,z,t) =>
    let f := Regular.rowLimit n N s m p
    max (max (f x) (f y)) (max (f z) (f t))

theorem sideError (N s k e a : ℕ) (w p : Bool) (v : Single.Output) {M : ℕ}
    (hm : sideLimit orders N s (Regular.mass N w) p v ≤ M) :
    let q := side orders N s k e (keepBits N) w p (Regular.model N a w) v
    ‖(Series.val q.value + residual N s w p q) - Single.decode N s k e w p v‖ ≤
      4*((M:ℝ)*stepSize a) := by
  cases v with
  | none =>
    simp only [side,residual,pending,Single.decode,integerEq,Int.cast_zero,add_zero,sub_zero,norm_zero]
    unfold stepSize
    positivity
  | some z =>
    rcases z with ⟨r,x,y,z,t⟩
    simp only [sideLimit,max_le_iff] at hm
    have h := Regular.rowError (M:=M) N s a w p
    have hx := shifted (core N s k w p r.high) (h _ hm.1.1)
    have hy := shifted (core N s k w p r.mid) (h _ hm.1.2)
    have hz := shifted (core N s k w p r.low) (h _ hm.2.1)
    have ht := shifted (leafCore N s e p r.tail) (h _ hm.2.2)
    have hh := sumPair (sumPair (sumPair hx hy) hz) ht
    simp only [side,plusEq,residual,leafEq,Single.decode]
    refine le_trans ?_ (hh.trans_eq (show _ = 4*((M:ℝ)*stepSize a) by ring))
    simp only [← farEq]
    exact le_of_eq (by congr 2; ring)

end Rectangles.Analysis.Digits.Fast.Parts
