import DigitPoles
import Scatter

namespace Rectangles.Analysis.Digits
open Finset Poles Spread
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def windowSum (N a : ℕ) :=
  combine (List.range N.sqrt) (fun i => if a ≤ N.sqrt+i then win N i else num 0)

def scalarCode (N : ℕ) (w : Bool) (p : Pair) :=
  mul (windowSum N p.1) (if w then num (p.1-p.2) else num 1)

def col (N : ℕ) (ord w : Bool) (d v : ℕ) :=
  combine (pairs (2*N.sqrt-1)) fun p =>
    mul (scalarCode N w p)
      (if ord then second w p.1 (p.1+p.2) d v else first w p.1 (p.1+p.2) d v)

def shift (N : ℕ) (ord : Bool) (d v : ℕ) :=
  mul (packed (col N ord false d v) (col N ord true d v))
    (phase d (v*((d-1)*((N+1)/2))))

noncomputable section
variable {N d : ℕ} {u : U d} {s : Source}

theorem winSumGood (hn : 2 ≤ N) (a : ℕ) :
    Good (windowSum N a) (phi N.sqrt (weights N) a : ℂ) := by
  rw [phi,Complex.ofReal_sum]
  apply summed List.nodup_range (by ext; simp)
  intro i hi
  by_cases h : a ≤ N.sqrt+i
  · simp only [ite_eq_left h]
    exact goodWin hn (mem_range.mp hi)
  · simpa only [ite_eq_right h,Nat.cast_zero,Complex.ofReal_zero] using goodNum 0

theorem scalarGood (hn : 2 ≤ N) (w : Bool) (p : Pair) :
    Good (scalarCode N w p) (scalar (weights N) N.sqrt w p) := by
  apply (winSumGood hn _).product
  cases w
  · simpa [Poles.factor] using goodNum 1
  · exact goodNum _

theorem colGood (hn : 2 ≤ N) (hd : 0 < d) (u : U d) (ord w : Bool) :
    Good (col N ord w d (val u)) (collect (Poles.column ord) N.sqrt (weights N) w (primitivePhase u)) := by
  rw [collect]
  apply summed (uniquePairs _) rfl
  intro p hp
  obtain ⟨ha,hj,_,_⟩ := Poles.included hp
  apply (scalarGood hn w p).product
  cases ord
  · exact goodFirst ha hj hd u w
  · exact goodSecond ha hj hd u w

theorem shiftGood (hn : 2 ≤ N) (hs : s ∈ Spread.sources N) (ord : Bool) :
    Good (shift N ord s.1 (val s.2)) (shifted N ord s) := by
  have hd : 0 < s.1 := (mem_Ico.mp (mem_sigma.mp hs).1).1
  rw [shifted,coefficient,jointWeightEq,convolutionValueEq _ _ _ _ hd,convolutionValueEq _ _ _ _ hd]
  apply ((colGood hn hd s.2 ord false).pack (colGood hn hd s.2 ord true)).product
  have hh : (primitivePhase s.2)⁻¹ = primitivePhase s.2 ^ (s.1-1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ',Nat.sub_add_cancel hd]
    exact (primitivePhaseOrder hd s.2).pow_eq_one
  rw [wave,hh,primitivePhase,← pow_mul,← pow_mul]
  exact goodPhase hd _

end
end Rectangles.Analysis.Digits
