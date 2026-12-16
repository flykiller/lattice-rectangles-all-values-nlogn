import FastTapeGenReady
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape
namespace Gen

open Tensor (Cap capTwo)
variable {p q : Family n} {d : Row n → ℕ}
structure PairReady (p q : Family n) (d : Row n → ℕ) : Prop where
  re : Ready p (fun x => 21*S x)
  im : Ready q (fun x => 21*S x)
  den : Calc (row n) d
  cap : ∀ x, Cap (d x) (21*S x)

theorem PairReady.norm (h : PairReady p q d) :
    Ready (fun x => normF (p x) (q x)) (fun x => 44*S x) := by
  apply ((h.re.mul h.re).plus (h.im.mul h.im)).up
  intro x; have := lo x; omega

def sqRe (p q : Family n) : Family n := fun x => diff (times (p x) (p x)) (times (q x) (q x))
def sqIm (p q : Family n) : Family n := fun x => times (lit 2) (times (p x) (q x))

theorem inputsReady (hn : n = Nodal.orders) :
    PairReady (re n) (im n) (fun x => denom x.N) ∧
    PairReady (sqRe (re n) (im n)) (sqIm (re n) (im n)) (fun x => denom x.N ^ 2) := by
  obtain ⟨hr,hi⟩ := coordsReady hn
  have two := litReady (const (row n) 2) (v:=fun _ => 1) (fun _ => capTwo)
  have hc := denCalc n
  refine ⟨⟨hr.up (fun _ => by omega),hi.up (fun _ => by omega),hc,?_⟩,
    ⟨((hr.mul hr).sub (hi.mul hi)).up ?_,(two.mul (hr.mul hi)).up ?_,hc.pow 2,?_⟩⟩
  · intro x; have := lo x; exact (Width.denomCap x.N).enlarge (by omega)
  · intro x; have := lo x; omega
  · intro x; have := lo x; omega
  · intro x; have := lo x; rw [pow_two]
    exact ((Width.denomCap x.N).times (Width.denomCap x.N)).enlarge (by omega)

theorem expCalc (n : ℕ) : Calc (row n) (fun x => 2^x.b) :=
  (show Calc (row n) (fun x => x.b) from input 6 (by decide)).exp (bLinear n)

theorem factorCalc (n : ℕ) : Calc (row n) (fun x => factor n x.N) :=
  (((const _ 2).mul (radius n)).pow n).mul (const _ (2*n))

def bySize (p q : Family n) (d : Row n → ℕ) : Family n :=
  fun x => diff (lit ((2^x.b*d x)^2)) (times (lit (factor n x.N^2)) (normF (p x) (q x)))

theorem PairReady.scale (h : PairReady p q d) :
    Ready (bySize p q d) (fun x => 370*S x) := by
  have hc : ∀ x : Row n, Cap (factor n x.N^2) (S x + S x) := by
    intro x; rw [pow_two]
    exact (Width.factorCap _ _).times (Width.factorCap _ _)
  have ht : ∀ x : Row n, Cap ((2^x.b*d x)^2) (230*S x) := by
    intro x
    have := lo x
    have hg : x.b ≤ 90*S x+1 := x.hb
    have ha := (show Cap (2^x.b) x.b from le_rfl).times (h.cap x)
    rw [pow_two]; exact (ha.times ha).enlarge (by omega)
  have a := litReady (((expCalc n).mul h.den).pow 2) ht
  have b := litReady ((factorCalc n).pow 2) hc
  exact (a.sub (b.mul h.norm)).up (fun x => by have := lo x; omega)

