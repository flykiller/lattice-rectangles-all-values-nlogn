import FastAdaptiveLayout
import FastChartSize
import FastOnlineArith
namespace Rectangles.Analysis.Digits.Fast.Online
open Line Line.Fixed Safe Far Level Transfer
open Nodal (orders)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

theorem offsetBound {u v : VecZ} (hu : mag u ≤ n) (hv : mag v ≤ n) :
    (Fields.offset N u v).cap ≤ offsetCap N n :=
  Nat.add_le_add (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left 3 hu)) (snapBound hu hv)

theorem triBound {x y X B : ℕ} (hx : x ≤ X) (hy : y ≤ X) (f : ℕ → VecZ)
    (h : ∀ j < i+1, mag (f j) ≤ B) :
    Fields.triangleLimit x y i f ≤ tri X B i := by
  apply totalMono
  intro j hj
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hx) _))
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hy) _))))) (h j hj)

variable {X Y Z B x y z : ℕ} {u : Box.Block} {C : ChartZ}

theorem poleBound (hx : x ≤ X) (hy : y ≤ X) (hu : blockCap u ≤ B)
    (h : Nodal.Address) (a : Fin 3) (e : Fin 2) :
    Fields.polesLimit n q (collectAxes q n h u).data a x y r e ≤
      poleMax n q X (B+B) r e := by
  apply Nat.mul_le_mul_left
  apply totalMono
  intro i hi
  apply Nat.mul_le_mul_left
  apply triBound hx hy
  intro j hj
  simp only [poleAt,collectAxes,tabulateEq _ _ a.isLt,takeAxis,tabulateEq _ _ e.isLt,
    triangleEq _ hi hj]
  exact (readCap u h _).trans (Nat.add_le_add hu hu)

theorem polyBound (hx : x ≤ X) (hy : y ≤ X) (hz : z ≤ Z) (hu : blockCap u ≤ B)
    (h : Nodal.Address) (a : Fin 3) :
    Fields.regularLimit n N m (collectAxes q n h u).data a x y z ≤
      polyMax n N m X (B+B) Z := by
  apply totalMono
  intro i hi
  apply Nat.mul_le_mul_left
  refine Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hz) _)) ?_
  apply totalMono
  intro j hj
  apply Nat.mul_le_mul_left
  apply triBound hx hy
  intro t ht
  simp only [regularAt,collectAxes,tabulateEq _ _ a.isLt,takeAxis,pyramidEq _ hi hj ht]
  exact (readCap u h _).trans (Nat.add_le_add hu hu)

theorem wtBound (hc : chartSize C ≤ Y) (a : Fin 3) :
    (Fields.weights N C p a).cap ≤ 3*Y*1 := by
  unfold chartSize at hc
  cases p
  · simp only [Fields.weights,Bool.false_eq_true,ite_false,Regular.natZ,Interp.rational]
    split <;> omega
  · simp only [Fields.weights,ite_true,Fields.signed,Fields.vec,Interp.exactZ,
      Series.vector,Interp.Ball.product,Interp.rational,Int.natAbs_zero,Nat.add_zero]
    split_ifs <;> omega

theorem fieldBound (hs : s < grid N) (hc : chartSize C ≤ Y) (hu : blockCap u ≤ B)
    (h : Nodal.Address) (w p : Bool) :
    Fields.boxLimit n q N s m w p C (collectAxes q n h u).data ≤ fieldCap n q N m Y B w := by
  let v := (collectAxes q n h u).data
  let d := denominator N
  let t := Box.axisA N s d C
  let A := Box.axis N s d C.o.1 C.o.2 1
  let L := Box.axis N s d C.s.b C.k C.s.B
  let r := 3*((Center.size N d*1)^1+1)*1
  have ht : mag t ≤ axisCap N Y := by
    unfold chartSize at hc
    exact axisBound hs (by omega) (by omega) (by omega)
  have he : mag A ≤ axisCap N Y := by
    unfold chartSize at hc
    exact axisBound hs (by omega) (by omega) (by omega)
  have hl : mag L ≤ axisCap N Y := by
    unfold chartSize at hc
    exact axisBound hs (by omega) (by omega) (by omega)
  let x := (Fields.offset N A t).cap
  let y := (Fields.offset N L t).cap
  let z := 3*8*(Fields.vec t).cap
  have hx : x ≤ offsetCap N (axisCap N Y) := offsetBound he ht
  have hy : y ≤ offsetCap N (axisCap N Y) := offsetBound hl ht
  have hz : z ≤ 3*8*axisCap N Y := Nat.mul_le_mul_left _ ht
  have hg (a : Fin 3) :
      3*(Fields.weights N C p a).cap*((if w then Fields.polesLimit n q v a x y r 1
        else Fields.polesLimit n q v a x y r 0) + Fields.regularLimit n N m v a x y z) ≤
          axisMax n q N m Y B w := by
    refine Nat.mul_le_mul (Nat.mul_le_mul_left 3 (wtBound hc a)) (Nat.add_le_add ?_
      (polyBound hx hy hz hu h a))
    cases w
    · exact poleBound hx hy hu h a 0
    · exact poleBound hx hy hu h a 1
  exact Nat.add_le_add (Nat.add_le_add (hg 0) (hg 1)) (hg 2)

