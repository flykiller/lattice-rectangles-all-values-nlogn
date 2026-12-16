import CachedRanges
import SweepProgram

namespace Rectangles.Analysis.Digits.Cached
open Line Safe _root_.Rectangles.Analysis.Tree Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

-- The two components use three and eight prefix reads, respectively.
def queryAt (N : ℕ) (u : Array ℤ) (a : Code) (t : Tables) (j : ℕ) (w : Bool) :=
  let p := node N a j
  let d := window N u p false
  let l := left N a t j
  let r := right N a t j
  if w then
    add (mul (window N u p true) (sub (mul (num j) (l false false)) (l false true)))
      (mul d (add (sub (sub (mul (num j) (r true false)) (mul (num 2) (r true true)))
        (mul (num j) (l true false))) (l true true)))
  else mul d (sub (sub (l false false) (num (rightSize N.sqrt j))) (r false false))

def sample (N : ℕ) (u : Array ℤ) (s : ℕ) (ids : List ℕ) :=
  let a := save (pointBits N) (pointCode N s)
  let t := build N a
  let c := fun w => combine ids (fun j => queryAt N u a t j w)
  packed (c false) (c true)

noncomputable section
open scoped Classical
variable {N s j : ℕ} {a : Code}

theorem queryGood (hn : 2 ≤ N) (ha : Good a (safePoint N s)) (hj : j ∈ indices N.sqrt) (w : Bool) :
    Good (queryAt N (weightTable N) a (build N a) j w) (query N w (safePoint N s) j) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  have hk : 0 < N.sqrt := Nat.sqrt_pos.mpr (by omega)
  obtain ⟨hd,hv⟩ := windowGood hn hl (nodeGood hn ha hl)
  have l := fun w p => leftGood hn ha w p j
  have r := fun w p => rightGood hn ha w p hu
  cases w
  · have hc := hd.product (((l false false).minus (goodNum (rightSize N.sqrt j))).minus (r false false))
    simpa only [queryAt,query,value,sum0,rightSizeEq,Bool.false_eq_true,ite_false] using hc
  · have hc := (hv.product (((goodNum j).product (l false false)).minus (l false true))).plus
      (hd.product (((((goodNum j).product (r true false)).minus
        ((goodNum 2).product (r true true))).minus
        ((goodNum j).product (l true false))).plus (l true true)))
    simpa only [queryAt,query,value,sum0,Bool.false_eq_true,ite_false,ite_true,
      mul_assoc (2:ℂ) (N.sqrt:ℂ),unscale hk,Nat.cast_ofNat] using hc

theorem sampleGood (hn : 2 ≤ N) (hs : s < grid N) {l : List Sweep.Event}
    (h : Sweep.Valid N (s+1) l) :
    Good (sample N (weightTable N) s (l.map Prod.fst)) (prunedData N s) := by
  let a := save (pointBits N) (pointCode N s)
  have ha := saveGood (pointGood hn s) (pointBits N)
  have hc (w : Bool) : Good (combine (l.map Prod.fst)
      (fun j => queryAt N (weightTable N) a (build N a) j w)) (pruned N w s) := by
    rw [Sweep.permute (Sweep.selected hn hs h),pruned]
    apply summed ((List.nodup_range.filter _).filter _) (chosenSet hn s)
    intro j hj
    rw [treeQueryEq]
    exact queryGood hn ha (mem_filter.mp hj).1 w
  exact (hc false).pack (hc true)

end
end Rectangles.Analysis.Digits.Cached
