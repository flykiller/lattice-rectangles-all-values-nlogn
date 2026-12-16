import BlockBatch
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
open Geometry
def batchPair (T : Prepared) (N s : ℕ) (w : Bool) (j : ℕ) :=
  let K := Nat.sqrt N
  let z := safePoint N s
  pair K j (dVal N z j) (dDot N z j) w
    (fun f p => if j ≤ K then interval (balanced N) (stagedStore T N s f p) 1 (j-1) else 0)
    (fun f p => interval (balanced N) (stagedStore T N s f p) (max 1 (j-K)) ((j-1)/2))

def batchLayer (T : Prepared) (N s : ℕ) (w : Bool) :=
  ∑ j ∈ Safe.keys N s, batchPair T N s w j

def batchInput (T : Prepared) (N s : ℕ) := pack (batchLayer T N s false) (batchLayer T N s true)

def batchCount (N n : ℕ) :=
  if 2^32 ≤ N then
    let T := batchAll N
    countFrom N (assembled N (Safe.rounded N (wideSpreadMain N)) (batchInput T N)) n
  else routedCount N n

theorem batchCountCorrect (hn : n ≤ N) : batchCount N n = ((rectangles n).card : ℤ) := by
  rw [← stagedCountCorrect hn,batchCount,batchAllEq]
  rfl

def totalJobs (N : ℕ) :=
  ∑ w : Bool, ∑ p : Bool, bankJobs N (batchBanks N w p)

theorem jobTotal (N : ℕ) : totalJobs N = vectorJobs N := by
  have he (w p : Bool) : bankJobs N (batchBanks N w p) = bankJobs N (batchBanks N false false) := by
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      ((bankJobsEq N _).trans (bankJobsEq N _).symm)
  unfold totalJobs
  have h := bankJobsEq N (batchBanks N false false)
  simp only [he,sum_const,card_univ,Fintype.card_bool,smul_eq_mul]
  omega

theorem batchResult (hN : 2^32 ≤ N) (hn : n ≤ N) :
    batchCount N n = ((rectangles n).card : ℤ) ∧
    updates N ≤ 559104*N ∧ totalJobs N ≤ 43585536*N :=
  ⟨batchCountCorrect hn,updatesLinear hN,(jobTotal N).le.trans (vectorLinear hN)⟩

end Rectangles.Analysis.Line
