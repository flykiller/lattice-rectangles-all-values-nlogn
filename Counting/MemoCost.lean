import MemoProgram

noncomputable section
namespace Rectangles.Analysis.Digits.Memo
open Line Spread.TwoPass
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N : ℕ}

-- Storage counts the capacities even when all delayed planes are forced.
def storage (N : ℕ) := width N + count N + count N*width N
def planeVisits (N : ℕ) := count N*width N*N.sqrt

theorem precisionRoot (N : ℕ) : precision N ≤ 2*N.sqrt+2 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  have h : N.sqrt+2 ≤ 2^(N.sqrt+1) := Nat.lt_two_pow_self
  rw [show 2*N.sqrt+2 = (N.sqrt+1)+(N.sqrt+1) by omega,pow_add]
  exact (show N+2 ≤ (N.sqrt+2)*(N.sqrt+2) by nlinarith [Nat.lt_succ_sqrt N]).trans
    (Nat.mul_le_mul h h)

theorem storageBound (hn : 2 ≤ N) : storage N ≤ 2563*N := by
  have hs : 1 ≤ N.sqrt := Nat.sqrt_pos.mpr (by omega)
  have hc : count N ≤ 640*N.sqrt := by
    have := precisionRoot N
    unfold count
    omega
  have hw : width N ≤ 3*N.sqrt := by unfold width; omega
  have hm := Nat.mul_le_mul hc hw
  unfold storage
  nlinarith only [hw,hc,hm,Nat.sqrt_le N,Nat.sqrt_le_self N]

theorem visitsBound (hn : 2 ≤ N) : planeVisits N ≤ 384*N*(precision N+1) := by
  have hs : 1 ≤ N.sqrt := Nat.sqrt_pos.mpr (by omega)
  have hw : width N*N.sqrt ≤ 3*N := by
    unfold width
    nlinarith only [Nat.sqrt_le N,Nat.sqrt_le_self N]
  rw [planeVisits,mul_assoc]
  exact (Nat.mul_le_mul_left (count N) hw).trans_eq (by unfold count; ring)

theorem levelWidth (hn : 2 ≤ N) {B : ℕ} (h : B < floorBits N + count N) :
    B ≤ 160*precision N+586 := by
  have he : floorBits N = bitsIn N := by
    simp only [floorBits,bitsIn,Spread.TwoPass.guard,widthEq]
  have := inputWidth hn
  unfold count at h
  omega

theorem result (hn : 2 ≤ N) :
    (run N).size = N ∧
    (∀ i < N, (run N).getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ)) ∧
    (Sparse.indexChecks N : ℝ) ≤ 256*N*Real.log N ∧
    Sparse.terms N + Cached.inserted N ≤ 272*N*N.sqrt ∧
    Cached.activeWork N + Cached.lookups N + Cached.lateWork N + planeVisits N ≤
      990902*N*(precision N+1) ∧
    Cached.cells N + storage N ≤ 2892*N+134 := by
  obtain ⟨_,_,hi,ht,hw,hc⟩ := Cached.accounting hn
  refine ⟨(correct N).1,(correct N).2,hi,ht,?_,?_⟩
  · exact (Nat.add_le_add hw (visitsBound hn)).trans_eq (by ring)
  · have := storageBound hn
    omega

end Rectangles.Analysis.Digits.Memo
