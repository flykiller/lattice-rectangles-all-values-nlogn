import FastPrepRoundGuide

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


variable {d : α → ℕ} {u' v' : α → Digits.Code} {z : α → ℂ}
open Line.ZTransform


namespace Algebraic
open Nodal (orders)
variable {l : ℕ} {u v : Digits.Code} {x' y' : ℝ} {a' : α → PairZ}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ

namespace Rounding
variable {s : ℤ} {M' : ℕ}

theorem spanValue (h : Num (env W) n) : Num (env W) (fun x ↦ span (n x)) :=
  ((Num.const 2).mul (h.add (Num.const 2))).add (Num.const 1)

theorem slackValue (h : Num (env W) n) : Num (env W) (fun x ↦ slack (n x)) :=
  (spanValue h).add (Num.const 2)

theorem unit (hu : Generator W u') (hv : Generator W v') (hm : Num (env W) n) (l : ℕ) :
    Shift (env W) (fun x ↦ bits l (n x) (u' x) (v' x)) := by
  have t := ((spanValue hm).mul hv.bound).add ((Num.const 2).mul hu.bound)
  have a := slackValue hm
  exact (guardUnit t l).add (shiftUnit (clog a) (sizedLog a))

theorem compute (hu : Generator W u') (hv : Generator W v') (hm : Num (env W) n) (l : ℕ) :
    Z (env W) (fun x ↦ rounded l (n x) (u' x) (v' x)) := by
  have b := unit hu hv hm l
  have a := (hu.eval _ b).re
  have c := (hv.eval _ b).re
  exact ((((Z.const 2).mul a).add c).add (slackValue hm).val).div ((Z.const 2).mul c)

def inverse (l d b : ℕ) (u : PairZ) : VecZ :=
  let v := CyclicRow.mag u
  let c := Digits.num (d*2^b)
  (rounded l (16*2^b) (Digits.mul u.1 c) v,
    rounded l (16*2^b) (Digits.mul (Digits.sub (Digits.num 0) u.2) c) v)

theorem components (ha : Pair W a') (hd : Num (env W) d) (hb : Shift (env W) n) (l : ℕ) :
    V (env W) (fun x ↦ inverse l (d x) (n x) (a' x)) := by
  have p : Num (env W) (fun x ↦ 2^n x) :=
    hb.val.eq (by intro; simp only [Nat.cast_pow,Nat.cast_ofNat])
  have c := Generator.num (hd.mul p)
  have m := (Num.const 16).mul p
  exact ⟨compute (ha.re.mul c) ha.mag m l,
    compute (((Generator.num (Num.const 0)).sub ha.im).mul c) ha.mag m l⟩
end Rounding
end Algebraic
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
