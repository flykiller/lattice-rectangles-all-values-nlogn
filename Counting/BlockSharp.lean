import BlockResult
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
open Geometry
variable {d u c : ℕ}

theorem dyadicCap {e : ℕ} (he : d = 2^e) (h : localScale N d ≤ 327680*leafM N) :
    localScale N d ≤ 262144*leafM N := by
  obtain ⟨j,hj⟩ := scalePower N he
  let q := Nat.clog 2 N.sqrt
  change localScale N d ≤ 2^18 * 2^(2*q/5)
  rw [hj,← pow_add]
  apply pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
  by_contra! hh
  have hx := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 19+2*q/5 ≤ j by omega)
  rw [pow_add,← hj] at hx
  change 2^19*leafM N ≤ _ at hx
  have hp : 0 < leafM N := (balanced N).pos
  omega

theorem middleSmall (hn : 2^32 ≤ N) (h : ¬ reuseAt N (balanced N).mid (balanced N).top) :
    localScale N (balanced N).mid ≤ 8192*leafM N := by
  let q := Nat.clog 2 N.sqrt
  have ht := dyadicCap (e:=4*q/5) rfl (fallbackTop hn h)
  have he : (balanced N).top ≤ 262144*leafM N := le_trans (le_max_right _ _) ht
  change 2^(4*q/5) ≤ 2^18*2^(2*q/5) at he
  rw [← pow_add] at he
  have hx := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  refine max_le (scaleRatio hn) ?_
  change 2^(3*q/5) ≤ 2^13*2^(2*q/5)
  rw [← pow_add]
  apply pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
  omega

theorem scaledFeed (hn : 2^32 ≤ N) (hd : leafM N ≤ d) (hc : 8192 ≤ c)
    (hh : ¬reuseAt N u d → localScale N d ≤ c*leafM N) :
    feedsAt N u d ≤ c*16*N := by
  unfold feedsAt
  split
  · rw [mul_one]
    exact (localSlotsBound hn hd).trans
      (Nat.mul_le_mul_right _ (by omega))
  · rename_i h
    calc
      _ ≤ (N.sqrt/d)*(16*N.sqrt*(c*leafM N))*(d/leafM N) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hh h)))
      _ = c*16*N.sqrt*(N.sqrt/d)*(d/leafM N*leafM N) := by ring
      _ ≤ c*16*N.sqrt*(N.sqrt/d)*d := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
      _ = c*Far.slots N d := by unfold Far.slots; ring
      _ ≤ _ := (Nat.mul_le_mul_left c (Far.slotBound N d)).trans_eq (by ring)

theorem jobSharp (hn : 2^32 ≤ N) : totalJobs N ≤ 18944000*N := by
  let L := balanced N
  let q := Nat.clog 2 N.sqrt
  have hl := Nat.le_of_dvd L.midPos L.divides
  have hm := Nat.le_of_dvd L.topPos L.divides'
  have hu := updatesLinear hn
  have h1 := localSlotsBound hn (le_refl L.leaf)
  rw [jobTotal]
  change 2*updates N + 4*(localSlots N L.leaf + feedsAt N L.leaf L.mid + feedsAt N L.mid L.top) ≤ _
  by_cases h : reuseAt N L.mid L.top
  · have h2 := scaledFeed hn hl (by decide : 8192 ≤ 262144) (u:=L.leaf)
      (fun hv => dyadicCap (e:=3*q/5) rfl (fallbackMid hn hv))
    have h3 := scaledFeed hn (hl.trans hm) (by decide : 8192 ≤ 8192) (u:=L.mid)
      (fun hv => (hv h).elim)
    linarith only [hu,h1,h2,h3]
  · have h2 := scaledFeed hn hl (by decide : 8192 ≤ 8192) (u:=L.leaf) (fun _ => middleSmall hn h)
    have h3 := scaledFeed hn (hl.trans hm) (by decide : 8192 ≤ 262144) (u:=L.mid)
      (fun hv => dyadicCap (e:=4*q/5) rfl (fallbackTop hn hv))
    linarith only [hu,h1,h2,h3]

theorem bothReuse (h1 : reuseAt N (balanced N).leaf (balanced N).mid)
    (h2 : reuseAt N (balanced N).mid (balanced N).top) : totalJobs N = 3*updates N := by
  rw [jobTotal]
  simp only [vectorJobs,updates,feedsAt,ite_eq_left h1,ite_eq_left h2]
  ring

theorem blockResult (hN : 2^32 ≤ N) (hn : n ≤ N) :
    batchCount N n = ((rectangles n).card : ℤ) ∧
    coeffBits N ≤ 8*precision N+72 ∧
    updates N ≤ 559104*N ∧ totalJobs N ≤ 18944000*N :=
  ⟨batchCountCorrect hn,coeffLinear (by omega),updatesLinear hN,jobSharp hN⟩

end Rectangles.Analysis.Line
