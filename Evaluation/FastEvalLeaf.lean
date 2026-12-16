import FastEvalReplay
namespace Rectangles.Analysis.Digits.Fast.NodeEval
open Line Line.Fixed Safe Far Level Transfer Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b l r i m a d : ℕ} {w p : Bool}

open Parts

def rateQ (N s m : ℕ) : Fraction :=
  ⟨9*(s:ℤ)*denominator N,(2*(Nat.clog 2 (N+2):ℤ)+69)*m,9*(denominator N:ℤ)*m⟩

theorem rateQEq (N s : ℕ) (hm : 0 < m) :
    Series.val (rateQ N s m) = Nodal.phaseRate N ((s:ℝ)/m) := by
  have hp := Real.pi_pos
  have hg : (0:ℝ) < grid N := by exact_mod_cast (gridAll N).1
  apply Complex.ext <;>
    simp only [rateQ,Series.val,Nodal.phaseRate,Nodal.angle,show denominator N = grid N from rfl,
      Safe.depth,precision] <;> push_cast <;> field_simp
  ring

def xy (N s m l : ℕ) :=
  let v := Short.key N s m l
  let z := rateQ N s m
  let x := minus (timesQ z (integer l)) (integer (nearest ((s:ℤ)*l) m))
  let y := timesQ (minus z (integer (nearest s m))) (integer (Short.width N))
  (localZ N x v.1,localZ N y v.2)

theorem xyEq (N s l : ℕ) (hm : 0 < m) :
    Series.val (xy N s m l).1 = displace N (Nodal.leafA N ((s:ℝ)/m) l) ∧
    Series.val (xy N s m l).2 = displace N (Nodal.leafB N ((s:ℝ)/m)) := by
  have he := Short.keyEq N s hm l
  rw [Int.cast_natCast] at he
  have ha : Series.val (minus (timesQ (rateQ N s m) (integer l))
      (integer (nearest ((s:ℤ)*l) m))) = Nodal.leafA N ((s:ℝ)/m) l := by
    rw [minusEq,timesQEq,rateQEq N s hm,integerEq,integerEq,nearestEq _ _ (by positivity)]
    simp only [Nodal.leafA,Line.tag,Nodal.angle,Int.cast_natCast,Int.cast_mul,div_mul_eq_mul_div]
  have hb : Series.val (timesQ (minus (rateQ N s m) (integer (nearest s m))) (integer (Short.width N))) =
      Nodal.leafB N ((s:ℝ)/m) := by
    rw [timesQEq,minusEq,rateQEq N s hm,integerEq,integerEq,nearestEq _ _ (by positivity)]
    simp only [Nodal.leafB,Nodal.angle,Int.cast_natCast,show Short.width N = leafM N from rfl]
  simp only [xy,he,Nodal.leafKey,← ha,← hb,localEq,and_self]

def leafQ (h N s m l n b : ℕ) (p : Bool) (u : Leaf) :=
  let z := xy N s m l
  sumQ (fun d => sumQ (fun j =>
    let v := fetchPair u d j
    timesQ (blendZ z.1 z.2 d j) (decodeZ N l b p (v.1.getD n 0,v.2.getD n 0))) (d+1)) h

theorem leafQEq (N s l n : ℕ) (hm : 0 < m) (p : Bool) (u : Leaf) :
    Series.val (leafQ orders N s m l n (keepBits N) p u) =
      Fixed.farValue N ((s:ℝ)/m) l n p u := by
  simp only [leafQ,sumQEq,timesQEq,decodeEq,blendZ,integerEq,Int.cast_natCast,
    powerQEq,(xyEq N s l hm).1,(xyEq N s l hm).2,Fixed.farValue,Fixed.blend]
  rfl

