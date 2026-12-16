import FastRootRuns
namespace Rectangles.Analysis.Digits.Fast.RootBank
open Line Line.Fixed Safe Far Level Single
open Nodal (orders)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
variable {N s b i c k m j a H R W : ℕ} {w p : Bool}
open Tensor (Cap)
open CyclicRow.Width (VectorFits Small)
open Rectangles.Paper (Word Runs State)
open CyclicRow.Ram (PerformsProduct productRuns roundBlock roundBlockSpec Holds output program decoded phaseProgram inputs)

def Seeds (N W : ℕ) :=
  let d := denominator N
  let t := prec N
  let g := t+extra 3
  (∀ j < stride d, SeedRun N W d g (j*1) ((seed d t 1 (stride d)).getD j 0)) ∧
  (∀ j < height d, SeedRun N W d g (j*stride d) ((seed d t (stride d) (height d)).getD j 0)) ∧
  ∀ j < d,
    PairRun N W t ((seed d t 1 (stride d)).getD (j%stride d) 0)
      ((seed d t (stride d) (height d)).getD (j/stride d) 0) ((table d t).getD j 0) ∧
    ‖unpack t ((table d t).getD j 0) - root d ^ j‖ ≤ stepSize t

theorem seeds (hn : 2^32 ≤ N) (hw : 8192*precision N ≤ W) : Seeds N W := by
  unfold Seeds
  intro d t g
  have ha (j : ℕ) (hj : j < stride d) :=
    seedRun (a:=1) hn hw hj (by rw [mul_one]; exact (Nat.le_of_lt_succ hj).trans (Nat.sqrt_le_self d))
  have hb (j : ℕ) (hj : j < height d) :=
    seedRun (a:=stride d) hn hw hj ((Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hj)).trans
      (Nat.div_mul_le_self d (stride d)))
  refine ⟨ha,hb,?_⟩
  intro j hj
  constructor
  · have hl := Nat.mod_lt j (show 0 < stride d from Nat.succ_pos _)
    have hh : j/stride d < height d := Nat.lt_succ_of_le (Nat.div_le_div_right hj.le)
    rw [table,tabGet _ _ hj]
    exact pairRun hn hw (ha _ hl).1 (hb _ hh).1
  · rw [tableEq _ hj]
    exact (splitGood (by omega : 0 < d) j).accurate t

def steps (N W : ℕ) :=
  let m := denominator N
  (stride m + height m)*(128*W^2) + m*(40*W+43)

def charge (a : ℕ) := 4*(24*128*a^2 + 4*(40*a+43))

theorem total (hn : 2^32 ≤ N) (a : ℕ) :
    let P := precision N
    let W := a*P
    4*steps N W ≤ charge a*N*P ∧
    4*steps N W*(6*W) ≤ (6*a*charge a)*N*P^2 := by
  intro P W
  have hp : 0 < P := Nat.clog_pos (by decide) (by omega)
  have he : denominator N ≤ 4*N := (gridBounds N (by omega)).2.1
  have hc : (stride (denominator N)+height (denominator N))*(128*W^2) ≤ 24*128*a^2*N*P := by
    have hh := Nat.mul_le_mul_right (128*a^2*P) (seedBound hn)
    unfold W P
    unfold P at hh
    nlinarith only [hh]
  have hl : denominator N*(40*W+43) ≤ 4*(40*a+43)*N*P := by
    have ht : 40*W+43 ≤ (40*a+43)*P := by unfold W; nlinarith only [hp]
    exact (Nat.mul_le_mul he ht).trans (le_of_eq (by ring))
  have ht : 4*steps N W ≤ charge a*N*P := by
    unfold steps charge
    dsimp only
    nlinarith only [hc,hl]
  exact ⟨ht,(Nat.mul_le_mul_right _ ht).trans (le_of_eq (by unfold W; ring))⟩
