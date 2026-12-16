import LocalCount
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s m l r d : ℕ}

theorem upperRatios (hn : 2^32 ≤ N) :
    baseScale N ≤ 32*(balanced N).top ∧ baseScale N ≤ 512*(balanced N).mid := by
  let q := Nat.clog 2 N.sqrt
  have hp : precision N ≤ 2*q+1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have ht : N.sqrt ≤ 2^q := Nat.le_pow_clog (by decide) _
    rw [pow_add,mul_comm 2 q,pow_mul]
    have hu : N.sqrt < N.sqrt+1 := Nat.lt_succ_self _
    rw [Nat.sqrt_lt] at hu
    have hk : 3 ≤ N.sqrt := by by_contra! h; rw [Nat.sqrt_lt] at h; omega
    nlinarith [Nat.pow_le_pow_left ht 2]
  have hk : 2^16 ≤ N.sqrt := by by_contra! h; rw [Nat.sqrt_lt] at h; omega
  have hq : 16 ≤ q := by
    have := Nat.clog_mono_right (b:=2) hk
    rwa [Nat.clog_pow _ _ (by decide)] at this
  have hsmall : q < 20 → (precision N+9)/10 ≤ 4 := by intro hh; have : precision N ≤ 39 := (by omega); omega
  change 2^9*(2^((precision N+9)/10))^2 ≤ 2^5*2^(4*q/5) ∧
    2^9*(2^((precision N+9)/10))^2 ≤ 2^9*2^(3*q/5)
  constructor <;> rw [← pow_mul,← pow_add,← pow_add] <;>
    apply pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) <;> omega

theorem slotsByFactor {c : ℕ} (hc : 0 < c) (hb : baseScale N ≤ c*d) :
    localSlots N d ≤ c*(16*N) := by
  have hm : localScale N d ≤ c*d := max_le hb (Nat.le_mul_of_pos_left _ hc)
  calc
    _ ≤ (N.sqrt/d)*(16*N.sqrt*(c*d)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
    _ = c * Far.slots N d := by unfold Far.slots; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Far.slotBound N d)

theorem bankSharp (hn : 2^32 ≤ N) (w p : Bool) :
    bankSlots (buildBanks N w p) ≤ 139776*N := by
  unfold bankSlots buildBanks rowSlots
  dsimp only
  rw [slotsExact,slotsExact,slotsExact]
  obtain ⟨ht,hm⟩ := upperRatios hn
  linarith only [slotsByFactor (by decide) ht,slotsByFactor (by decide) hm,
    slotsByFactor (by decide) (scaleRatio hn)]

end Rectangles.Analysis.Line
