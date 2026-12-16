import BlockBuild
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
open Geometry
variable {d : ℕ}

def testsAt (N d : ℕ) (f : ℕ → ℕ) :=
  ∑ j ∈ range (N.sqrt/d), ∑ _k ∈ range (bins N (localScale N d)),
    if f ((j+1)*d) = (j+1)*d then 0 else (Ioc (j*d) ((j+1)*d)).card

def allTests (N : ℕ) :=
  let L := balanced N
  4*(testsAt N L.top (fun _ => 0) + testsAt N L.mid (fun x => x/L.top*L.top)
      + testsAt N L.leaf (fun x => x/L.mid*L.mid))

theorem testBudget (N d : ℕ) (f : ℕ → ℕ) :
    testsAt N d f ≤ 16*N*localScale N d := by
  calc
    _ ≤ ∑ _j ∈ range (N.sqrt/d), ∑ _k ∈ range (bins N (localScale N d)), d := by
      refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
      split
      · omega
      rw [Nat.card_Ioc,Nat.succ_mul,Nat.add_sub_cancel_left]
    _ = Far.slots N d * localScale N d := by
      simp only [sum_const,card_range,smul_eq_mul,bins,Far.slots]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Far.slotBound N d)

theorem topFourth (N : ℕ) : (balanced N).top ≤ 8*rad N^4 := by
  obtain ⟨_,ha,hb,hc⟩ := levels N
  refine ha.trans ((Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_left _ hc))).trans_eq ?_)
  ring

theorem testTotal (hn : 2^32 ≤ N) : allTests N ≤ 1536*N*rad N^4 := by
  let L := balanced N
  have hh : 16 ≤ rad N := by
    have hp : 31 ≤ precision N := by
      by_contra! h
      have ha : N+2 ≤ 2^30 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by exact (show precision N ≤ 30 by omega))
      omega
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 4 ≤ (precision N+9)/10 by omega)
  have he : baseScale N ≤ 8*rad N^4 := by
    unfold baseScale
    have := Nat.mul_le_mul_right (rad N^2) (Nat.pow_le_pow_left hh 2)
    nlinarith
  have ht := topFourth N
  have hm := (Nat.le_of_dvd L.topPos L.divides').trans ht
  have hl := (Nat.le_of_dvd L.midPos L.divides).trans hm
  have ha (d : ℕ) (hd : d ≤ 8*rad N^4) (f : ℕ → ℕ) :
      testsAt N d f ≤ 16*N*(8*rad N^4) :=
    (testBudget N d f).trans (Nat.mul_le_mul_left _ (max_le he hd))
  exact (Nat.mul_le_mul_left 4 (Nat.add_le_add (Nat.add_le_add
    (ha _ ht (fun _ => 0)) (ha _ hm (fun x => x/L.top*L.top)))
    (ha _ hl (fun x => x/L.mid*L.mid)))).trans_eq (by ring)

theorem testPower (hn : 2^32 ≤ N) : allTests N ^ 5 ≤ (1536^5*2048^2)*N^7 := by
  refine (Nat.pow_le_pow_left (testTotal hn) 5).trans ?_
  calc
    _ = 1536^5*N^5*(rad N^10)^2 := by ring
    _ ≤ 1536^5*N^5*(2048*N)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (tenthBound (by omega)) 2)
    _ = _ := by ring

def updates (N : ℕ) :=
  let L := balanced N
  4*(localSlots N L.top + localSlots N L.mid + localSlots N L.leaf)

theorem updatesLinear (hn : 2^32 ≤ N) : updates N ≤ 559104*N := by
  have h := bankSharp hn false false
  unfold bankSlots buildBanks rowSlots at h
  dsimp only at h
  rw [slotsExact,slotsExact,slotsExact] at h
  unfold updates
  dsimp only
  omega

end Rectangles.Analysis.Line
