import RoundFFT
import RoundSigned
import FixedInteger
import RoundDivision
noncomputable section
namespace Rectangles.Analysis.Line.Final
open Far Safe Fixed Words Geometry
open scoped Classical
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
variable {N n : ℕ}

-- The clipped chart bound covers every size on the original grid.
def capacity (N : ℕ) := N

theorem capacityBounds (N : ℕ) :
    N ≤ capacity N ∧ capacity N ≤ N+1 ∧ capacity N = N := ⟨le_rfl, Nat.le_succ _, rfl⟩

theorem capacityPrecision (N : ℕ) : precision (capacity N) ≤ precision N + 1 :=
  Nat.le_succ _

def samples (N : ℕ) :=
  if 2^32 ≤ N then Fixed.batchInput (integerBuild (capacity N)) (capacity N)
  else routedInput N

def coefficients (N : ℕ) :=
  let m := capacity N
  SharedFFT.collect m (Safe.rounded m (wideSpreadMain m)) (samples N)

theorem inputCorrect (hN : 2 ≤ N) (hn : n ≤ N) :
    countFrom (capacity N) (coefficients N) n = ((rectangles n).card : ℤ) := by
  obtain ⟨hl,_,_⟩ := capacityBounds N
  rw [coefficients,SharedFFT.collectEq (hN.trans hl)]
  by_cases hh : 2^32 ≤ N
  · have h := integerCountCorrect (hn.trans hl)
    rw [integerCount,ite_eq_left (hh.trans hl)] at h
    rwa [samples,ite_eq_left hh]
  · have h := routedCountCorrect hn
    rw [routedCount,ite_eq_left hN] at h
    rw [samples,ite_eq_right hh]
    exact h

def moments (N : ℕ) (x y : ℕ → ℤ) :=
  Build.fill (⟨0,0,0,0,0⟩ : Moments)
    (fun k a => update a (k+1:ℕ) (x (k+1)) (y (k+1))) N

theorem momentsRead (hn : n ≤ N) (x y : ℕ → ℤ) :
    (moments N x y).out.getD n ⟨0,0,0,0,0⟩ = Rectangles.scan x y n := by
  rw [moments,(Build.fillSpec _ _ _).1]
  exact scanEq _ _ (Rectangles.scan x y) rfl (fun _ => rfl) hn

def outputArray (N m : ℕ) (Z : ℕ → ℂ) :=
  let h := sieved m 1 (roundedPair Z) (fun _ _ => 0)
  let t := (moments N (Rectangles.X (h false)) (Rectangles.Y (h true))).out
  Array.ofFn fun i : Fin N => baseline (i.val+1:ℕ) + Rectangles.value (t.getD i.val ⟨0,0,0,0,0⟩) (i.val+1:ℕ)

theorem outputRead (hn : n < N) (m : ℕ) (Z : ℕ → ℂ) :
    (outputArray N m Z).getD n 0 = countFrom m Z (n+1) := by
  rw [outputArray,tabGet _ _ hn]
  simp only [momentsRead hn.le]
  rfl

def allCounts (N : ℕ) : Array ℤ :=
  if 2 ≤ N then outputArray N (capacity N) (coefficients N)
  else Array.replicate N 0

theorem allCorrect (N : ℕ) :
    (allCounts N).size = N ∧
    ∀ n < N, (allCounts N).getD n 0 = ((rectangles (n+1)).card : ℤ) := by
  unfold allCounts
  split
  · rename_i h
    exact ⟨Array.size_ofFn,fun _ hn => (outputRead hn (capacity N) (coefficients N)).trans (inputCorrect h hn)⟩
  · rename_i h
    refine ⟨Array.size_replicate,fun n hn => ?_⟩
    have hh := routedCountCorrect (show n+1 ≤ N from hn)
    rw [routedCount,ite_eq_right h] at hh
    simpa [Array.getD_eq_getD_getElem?,hn] using hh

-- The clipped chart uses the requested size itself.
def tabConstant := workConstant Build.Q Build.D
def tableCharge (N : ℕ) := tableWork Build.Q Build.D (capacity N)
def fftCharge (N : ℕ) := SharedFFT.correction (capacity N) (samples N)

theorem tableCostExact (hn : 2^32 ≤ N) :
    tableCharge N ≤ tabConstant*N*(precision N+1) :=
  Fixed.tableBound Build.Q Build.D hn

theorem workScale (k : ℕ) (h : 0 < N) :
    k*capacity N*(precision (capacity N)+1) ≤ 4*k*N*(precision N+1) := by
  have h1 : capacity N ≤ 2*N := by have := capacityBounds N; omega
  have h2 : precision (capacity N)+1 ≤ 2*(precision N+1) := by have := capacityPrecision N; omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left k h1) h2).trans_eq (by ring)

theorem tableCost (hn : 2^32 ≤ N) :
    tableCharge N ≤ 4*tabConstant*N*(precision N+1) := by
  have hc := capacityBounds N
  have h : 0 < N := by omega
  exact (Fixed.tableBound Build.Q Build.D (N:=capacity N) (hn.trans hc.1)).trans
    (workScale tabConstant h)

theorem fftCost (hn : 2 ≤ N) :
    (fftCharge N).loads ≤ 8*N ∧ (fftCharge N).outputs ≤ 8*N*(precision N+3) := by
  have h := capacityBounds N
  have hm := hn.trans h.1
  have ht := (gridBounds _ hm).2.1
  have hu : 4*capacity N ≤ 8*N := by omega
  have hp : precision (capacity N)+2 ≤ precision N+3 := by have := capacityPrecision N; omega
  have he := SharedFFT.correctionCost hm (samples N)
  exact ⟨he.2.1.le.trans (ht.trans hu),he.2.2.2.trans (Nat.mul_le_mul hu hp)⟩

def rowStorage (N : ℕ) :=
  ∀ a i j d m, a ≤ precision N → i < widthA N → j < widthA N → d ≤ 2 → m ≤ N.sqrt →
    ∀ p s, fits (rowSigned N) ((rowRun N a i j d p).getD m 0 s)

def boxStorage (N : ℕ) :=
  ∀ z ∈ shapeCodes N, ∀ k ∈ keysZ N globalCap, ∀ t f, ∀ v ∈ boxRun N z k t f, fits (boxSigned N) v

theorem result (hn : 2^32 ≤ N) :
    let m := capacity N
    (allCounts N).size = N ∧
    (∀ n < N, (allCounts N).getD n 0 = ((rectangles (n+1)).card : ℤ)) ∧
    tableCharge N ≤ 4*tabConstant*N*(precision N+1) ∧
    (fftCharge N).loads ≤ 8*N ∧ (fftCharge N).outputs ≤ 8*N*(precision N+3) ∧
    readerJobs (Fixed.reader m) m ≤ 18944000*m ∧
    rowStorage m ∧ boxStorage m ∧
    10*rowSigned m ≤ rowSlope*precision m+rowIntercept ∧
    10*boxSigned m ≤ boxSlope*precision m+boxIntercept ∧
    signedBits m ≤ 21*precision m + 3*(2*precision m/5) + 131 + matrixBits + Nat.clog 2 Nodal.orders ∧
    ∀ k w p d j i, d < Nodal.orders → i ≤ leafM m →
      fits (signedBits m) ((integerColumn m k w p d j).out.getD i 0) := by
  intro m
  obtain ⟨hl,_,_⟩ := capacityBounds N
  have hm : 2^32 ≤ m := hn.trans hl
  obtain ⟨ha,hb⟩ := fftCost (N:=N) (by omega)
  obtain ⟨_,_,hj,_,hs,hf⟩ := integerResult hm (le_refl m)
  exact ⟨(allCorrect N).1,(allCorrect N).2,tableCost hn,ha,hb,hj,
    fun _ _ _ _ _ a b c d e => rowFits a b c d e,
    fun _ a _ b => boxFits a b,(widths m).1,(widths m).2,hs,hf⟩

end Rectangles.Analysis.Line.Final
