import FastRowCode
import FastPoleCore

namespace Rectangles.Analysis.Digits.Fast.Center
open Line Line.Fixed Line.ZTransform
open Series (rawPhase)
set_option maxHeartbeats 650000

def divideRound (a v : VecZ) (h t : ℕ) :=
  let f := Series.ratioZ a v
  shrink (4*(t:ℤ)*f.den) (f.re*h,f.im*h)

def compute (a : Scales) (N : ℕ) (x : ℤ) (m i : ℕ) (u : ℤ) (p : Bool) (d : ℕ) :=
  let v := component (rawPhase N x m i u) d
  let z := choose a d
  if p then divideRound z v i N.sqrt else divideRound z v 1 1

def nearestTerm (a : Scales) (N : ℕ) (x : ℤ) (m : ℕ) (r : Row)
    (p : Bool) (d k : ℕ) :=
  compute a N x m (Line.index r k) (r.base+r.delta*k) p d

-- Count the iterations of the two integer arctangent sums in preparation.
def arcRun (a D n : ℕ) :=
  n.fold (fun j _ (z : Seeds.Arc × ℕ) =>
    let s := z.1
    (⟨s.power*a*a,-s.sign,s.acc + s.sign * (↑(D / (s.power*(2*j+1))) : ℤ)⟩,z.2+1))
    (⟨a,1,0⟩,0)

theorem arcRunEq (a D n : ℕ) : arcRun a D n = (Seeds.arc a D n,n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold arcRun Seeds.arc at *
    simp only [Nat.fold_succ,ih]

def piRun (h : ℕ) :=
  let k := h+6
  let D := 2^(2*k)
  let a := arcRun 2 D k
  let b := arcRun 3 D k
  (ZTransform.shrink (2^(h+12)) (4*(a.1.acc+b.1.acc),0),a.2+b.2)

theorem piRunEq (h : ℕ) : piRun h = (Series.piCode.eval h,2*(h+6)) := by
  simp only [piRun,arcRunEq,Series.piCode,Seeds.piNum,two_mul]

def piBits (g b : ℕ) :=
  b+2+extra (g+g+1)+extra (g+1+1)+extra 2+extra (2+4+1)

-- A single rounded value of pi is used to form both outputs.
def setup (N m b : ℕ) :=
  let g := size N m
  let t := piRun (piBits g b)
  let f := mul (num g) (inv 1 (mul (num 2) ⟨4,fun _ => t.1⟩))
  (twice f (b+2),t.2)

theorem setupEq (N m b : ℕ) :
    setup N m b = (prepare N m b,2*(piBits (size N m) b+6)) := by
  simp only [setup,piRunEq,prepare,twice,base,mul,num,inv,piBits,Series.piCode,Nat.mul_one]

def init (N m b : ℕ) := constants N m (setup N m b).1

theorem phaseEq (N m : ℕ) (a : Scales) (x : ℤ) (i : ℕ) (u : ℤ) (s : ℕ) :
    (phase (constants N m a) x i u).run s = (rawPhase N x m i u,s+5) := by
  change (((i:ℤ)*(-((2*(Nat.clog 2 (N+2):ℤ)+69)*m)),(x*i-u*m)*(9*Short.modulus N)),s+5) = _
  simp [Series.rawPhase,mul_assoc]

theorem squareEq (v : VecZ) (s : ℕ) :
    (square v).run s = (times v v,s+5) := by
  change ((v.1*v.1-v.2*v.2,v.1*v.2+v.1*v.2),s+5) = _
  simp only [times,mul_comm v.2 v.1]

theorem scaledQuotientEq (a v : VecZ) (h t s : ℕ) :
    (scaledQuotient a v h t).run s = (divideRound a v h t,s+19) := by
  let f := Series.ratioZ a v
  have hh : ∀ l : ℤ, 2*(h:ℤ)*l = 2*(l*h) := by intro l; ring
  have he : (quotient a v).run s = (f,s+9) := by
    simp only [f,Series.ratioZ,pow_two]
    rfl
  change (let z := (quotient a v).run s
          let Y := 4*(t:ℤ)*z.1.den
          (((2*(h:ℤ)*z.1.re+Y)/(2*Y),(2*(h:ℤ)*z.1.im+Y)/(2*Y)),z.2+10)) = _
  rw [he]
  dsimp only
  rw [hh f.re,hh f.im]
  rfl

theorem bindEq {α β : Type} (f : Count α) (g : α → Count β) (s : ℕ) :
    (f >>= g).run s = (g (f.run s).1).run (f.run s).2 := rfl

theorem pureEq {α : Type} (a : α) (s : ℕ) : (pure a : Count α).run s = (a,s) := rfl

theorem positionEq (r : Row) (k s : ℕ) :
    (position r k).run s = ((Line.index r k,r.base+r.delta*k),s+4) := rfl

theorem termEq (N m : ℕ) (a : Scales) (x : ℤ) (r : Row) (p : Bool) (d k s : ℕ) :
    (evaluateTerm (constants N m a) x r p d k).run s =
      (nearestTerm a N x m r p d k,s+(if d = 1 then 28 else 33)) := by
  by_cases hd : d = 1 <;> cases p <;>
    simp only [evaluateTerm,bindEq,positionEq,phaseEq,hd,ite_true,ite_false,Bool.false_eq_true,
      squareEq,pureEq,scaledQuotientEq,nearestTerm,compute,component] <;> rfl

end Rectangles.Analysis.Digits.Fast.Center
