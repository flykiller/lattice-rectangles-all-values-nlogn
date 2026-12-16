import FastConvolve
import FastResult
namespace Rectangles.Analysis.Digits.Fast.Machine
open Line Line.Fixed Poles Finset Spread Spread.TwoPass
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N : ℕ}

def shiftAt (t : Memo.Bank) (N : ℕ) (ord : Bool) : Source → Code :=
  let a := shelf t N ord false
  let b := shelf t N ord true
  let ca := coeffs N ord false
  let cb := coeffs N ord true
  fun s =>
    let v := (s.2 : ZMod s.1).val
    mul (packed (valueAt a ca s.2) (valueAt b cb s.2))
      (Digits.phase s.1 (v*((s.1-1)*((N+1)/2))))

def order (t : Memo.Bank) (N : ℕ) (ord : Bool) : Source → VecZ :=
  let f := shiftAt t N ord
  fun s => (f s).eval (Memo.floorBits N)

def make (N : ℕ) : Payload :=
  let t := Memo.build N
  ⟨order t N false,order t N true,Cached.samples N⟩

def run (N : ℕ) :=
  if 2 ≤ N then compute N (make N) else Array.replicate N (0:ℤ)

theorem shiftGood (hn : 2 ≤ N) (ord : Bool) {s : Source} (hs : s ∈ Spread.sources N) :
    Good (shiftAt (Memo.build N) N ord s) (shifted N ord s) := by
  have hd : s.1 ∈ Ico 1 (4*N.sqrt) := (mem_sigma.mp hs).1
  have hp : 0 < s.1 := (mem_Ico.mp hd).1
  rw [shifted,coefficient,jointWeightEq]
  apply ((valueGood hn hd ord false s.2).pack (valueGood hn hd ord true s.2)).product
  have hh : (primitivePhase s.2)⁻¹ = primitivePhase s.2 ^ (s.1-1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ',Nat.sub_add_cancel hp]
    exact (primitivePhaseOrder hp s.2).pow_eq_one
  rw [wave,hh,primitivePhase,← pow_mul,← pow_mul]
  exact goodPhase hp _

theorem orderGood (hn : 2 ≤ N) (ord : Bool) :
    Transfer.Accurate N ord (order (Memo.build N) N ord) := by
  intro s hs
  have hh : Memo.floorBits N = bitsIn N := by
    simp only [Memo.floorBits,bitsIn,TwoPass.guard,widthEq]
  simp only [order,hh]
  exact (shiftGood hn ord hs).accurate _

theorem ready (hn : 2 ≤ N) : Ready N (make N) := by
  refine ⟨orderGood hn false,orderGood hn true,(Cached.follows N (grid N)).2.2.2,fun j hj => ?_⟩
  rw [two_mul]
  exact (Cached.accurate hn (le_refl (grid N)) j hj).trans (le_add_of_nonneg_right (small _))

theorem correct (N : ℕ) :
    (run N).size = N ∧
    ∀ i < N, (run N).getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ) := by
  unfold run
  split
  · rename_i h
    exact computed h (ready h)
  · rename_i h
    simpa only [Memo.run,ite_eq_right h] using Memo.correct N

theorem refinement (N : ℕ) : run N = Fast.run N := by
  obtain ⟨hs,he⟩ := correct N
  obtain ⟨hd,hf⟩ := Fast.correct N
  apply Array.ext (hs.trans hd.symm)
  intro i hi hj
  have h := (he i (hi.trans_eq hs)).trans (hf i (hj.trans_eq hd)).symm
  simpa [Array.getD_eq_getD_getElem?,hi,hj] using h

end Rectangles.Analysis.Digits.Fast.Machine
