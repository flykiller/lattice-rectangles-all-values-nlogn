import DigitWindow

namespace Rectangles.Analysis.Digits
open Line Line.Fixed Safe Finset _root_.Rectangles.Analysis.Tree
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def leftList (K j : ℕ) := if j ≤ K then (List.range j).filter (fun b => 1 ≤ b) else []
def rightList (K j : ℕ) :=
  (List.range ((j-1)/2+1)).filter (fun b => max 1 (j-K) ≤ b)

def leftCode (N s j : ℕ) (w : Bool) (b : ℕ) :=
  let v := dcode N s j false
  let g := gCode N s b
  if w then mul (sub (num j) (num b))
    (sub (mul (dcode N s j true) g) (mul v (mCode N s b)))
  else mul v g

def rightCode (N s j : ℕ) (w : Bool) (b : ℕ) :=
  let v := dcode N s j false
  if w then mul (sub (num j) (mul (num 2) (num b))) (mul v (mCode N s b))
  else neg (mul v (add (num 1) (gCode N s b)))

def queryCode (N s j : ℕ) (w : Bool) :=
  add (combine (leftList N.sqrt j) (leftCode N s j w))
    (combine (rightList N.sqrt j) (rightCode N s j w))

def prunedCode (N s : ℕ) (w : Bool) := combine (chosenList N s) (fun j => queryCode N s j w)
def sampleCode (N s : ℕ) := packed (prunedCode N s false) (prunedCode N s true)
def samples (N : ℕ) := Array.ofFn fun i : Fin (grid N) => (sampleCode N i.val).eval (workBits N)

noncomputable section
open scoped Classical
variable {N s j b : ℕ}

theorem leftSpec (K j : ℕ) :
    (leftList K j).Nodup ∧ (leftList K j).toFinset = leftSet K j := by
  rw [leftList,leftSet]
  split
  · refine ⟨List.nodup_range.filter _,?_⟩
    ext b
    simp only [List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq,mem_Icc]
    omega
  · simp

theorem rightSpec (K j : ℕ) :
    (rightList K j).Nodup ∧ (rightList K j).toFinset = rightSet K j := by
  refine ⟨List.nodup_range.filter _,?_⟩
  ext b
  simp only [rightList,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq,rightSet,mem_Icc]
  omega

theorem queryGood (hn : 2 ≤ N) (s : ℕ) (hj : 0 < j) (w : Bool) :
    Good (queryCode N s j w) (query N w (safePoint N s) j) := by
  rw [queryEq N (by omega)]
  obtain ⟨hv,hd⟩ := dGood hn s hj
  apply Good.plus
  · apply summed (leftSpec _ _).1 (leftSpec _ _).2
    intro b hb
    have hp : 0 < b := by
      unfold leftSet at hb
      split at hb
      · exact (mem_Icc.mp hb).1
      · simp at hb
    obtain ⟨hg,hm⟩ := pointKernels hn s hp
    cases w
    · exact hv.product hg
    · exact ((goodNum j).minus (goodNum b)).product ((hd.product hg).minus (hv.product hm))
  · apply summed (rightSpec _ _).1 (rightSpec _ _).2
    intro b hb
    have hp : 0 < b := (le_max_left 1 _).trans (mem_Icc.mp hb).1
    obtain ⟨hg,hm⟩ := pointKernels hn s hp
    have h1 : Good (num 1) 1 := by simpa using goodNum 1
    have h2 : Good (num 2) 2 := by simpa using goodNum 2
    cases w
    · exact (hv.product (h1.plus hg)).negate
    · exact ((goodNum j).minus (h2.product (goodNum b))).product (hv.product hm)

theorem prunedGood (hn : 2 ≤ N) (s : ℕ) (w : Bool) :
    Good (prunedCode N s w) (pruned N w s) := by
  rw [pruned]
  apply summed ((List.nodup_range.filter _).filter _) (chosenSet hn s)
  intro j hj
  rw [treeQueryEq]
  exact queryGood hn s (mem_Ico.mp (mem_filter.mp hj).1).1 w

theorem sampleGood (hn : 2 ≤ N) (s : ℕ) :
    Good (sampleCode N s) (prunedData N s) :=
  (prunedGood hn s false).pack (prunedGood hn s true)

end
end Rectangles.Analysis.Digits
