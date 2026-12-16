import DigitProgram
import CachedCode
namespace Rectangles.Analysis.Digits.Cached
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 1050000
set_option maxRecDepth 8192

def scale (N : ℕ) := workBits N + 64*(precision N+2)
def kernelBits (N : ℕ) := scale N + 8*(precision N+2)
def powerBits (N : ℕ) := kernelBits N + 16*(precision N+2)
def pointBits (N : ℕ) := powerBits N + 12*(precision N+2)

def weightTable (N : ℕ) := WindowDigits.clipped N (scale N)
def weightAt (N : ℕ) (t : Array ℤ) (i : ℕ) :=
  stored (win N i) (scale N) (t.getD i 0,0)

structure Node where
  z : Code
  g : Code
  m : Code

def node (N : ℕ) (a : Code) (j : ℕ) : Node :=
  let v := save (powerBits N) (binary a j)
  ⟨v,save (kernelBits N) (geomAt (2*N) v),save (kernelBits N) (momentAt (2*N) v)⟩

def window (N : ℕ) (t : Array ℤ) (p : Node) (dot : Bool) :=
  combine (List.range N.sqrt) fun i =>
    let T := N.sqrt+i
    let b := if dot then add (mul (num T) p.g) p.m else p.g
    mul (weightAt N t i) (mul (binary p.z T) b)

noncomputable section
variable {N s j i : ℕ} {a : Code} {p : Node}

structure Represents (p : Node) (x : ℂ) : Prop where
  z : Good p.z x
  g : Good p.g (geom x)
  m : Good p.m (moment x)

theorem weightGood (hn : 2 ≤ N) (hi : i < N.sqrt) :
    Good (weightAt N (weightTable N) i) (weights N i:ℂ) :=
  storedGood (goodWin hn hi) _ _ ((goodWin hn hi).accurate _)

theorem nodeGood (hn : 2 ≤ N) (ha : Good a (safePoint N s)) (hj : 0 < j) :
    Represents (node N a j) (safePoint N s^j) := by
  obtain ⟨he,hu⟩ := pointNorm hn s
  have ht := he.trans_lt hu
  have hp := pow_lt_one₀ (norm_nonneg _) ht hj.ne'
  have hv : ‖safePoint N s^j‖ < 1 := by rwa [norm_pow]
  have hx : safePoint N s^j ≠ 1 := by intro h; rw [h,norm_one] at hv; exact hv.false
  have hz := saveGood (binaryGood ha ht.le j) (powerBits N)
  have hc : ‖(1-safePoint N s^j)⁻¹‖ ≤ ((2*N:ℕ):ℝ) := by
    have hr : 1-boosted N^j ≤ ‖1-safePoint N s^j‖ := by
      simpa only [norm_one,norm_pow,he] using norm_sub_norm_le (1:ℂ) (safePoint N s^j)
    rw [norm_inv,Nat.cast_mul,Nat.cast_ofNat]
    rw [he] at hp
    exact (inv_anti₀ (sub_pos.mpr hp) hr).trans (capSize hn hj).2
  obtain ⟨hg,hm⟩ := hz.kernel hx hc
  exact ⟨hz,saveGood hg _,saveGood hm _⟩

theorem windowGood (hn : 2 ≤ N) (hj : 0 < j) (hp : Represents p (safePoint N s^j)) :
    Good (window N (weightTable N) p false) (dVal N (safePoint N s) j) ∧
    Good (window N (weightTable N) p true) (dDot N (safePoint N s) j) := by
  obtain ⟨he,hu⟩ := pointNorm hn s
  have hx : ‖safePoint N s^j‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (he.trans_lt hu) hj.ne'
  rw [dVal,dDot,averageTail _ (by omega),averageDot _ (by omega) hx]
  constructor
  · apply summed List.nodup_range (by ext; simp)
    intro i hi
    exact (weightGood hn (mem_range.mp hi)).product ((binaryGood hp.z hx.le _).product hp.g)
  · apply summed List.nodup_range (by ext; simp)
    intro i hi
    exact (weightGood hn (mem_range.mp hi)).product ((binaryGood hp.z hx.le _).product
      (((goodNum _).product hp.g).plus hp.m))

end
end Rectangles.Analysis.Digits.Cached
