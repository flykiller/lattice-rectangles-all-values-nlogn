import FastLedgerFactorTables

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}
namespace Factors

theorem restPos (h : 0 < k) : 0 < rest k :=
  Nat.div_pos (Nat.le_of_dvd h (primaryDiv _)) (primaryPos _)

theorem restDiv (k : ℕ) : rest k ∣ k :=
  ⟨primary k,by rw [Nat.mul_comm,restored]⟩

theorem leastDvd (h : 1 < k) : least k ∣ k := by
  rw [selected h];exact Nat.minFac_dvd _

theorem leastIn (h : 1 < k) : least k ∈ CRT.bases k :=
  CRT.memBase.mpr (Nat.mem_primeFactors.mpr ⟨leastPrime k,leastDvd h,by omega⟩)

theorem splits (h : 0 < k) : (least k).Coprime (rest k) :=
  Nat.coprime_ordCompl (leastPrime _) h.ne'

theorem smallRest (h : 1 < k) : rest k < k := by
  have hp := (CRT.primePower (leastIn h)).2.1
  exact Nat.div_lt_self (by omega) ((leastPrime k).one_lt.trans_le (Nat.le_self_pow hp.ne' _))

theorem sorted (k : ℕ) : (CRT.bases k).Pairwise (· ≤ ·) :=
  (Nat.primeFactorsList_sorted k).pairwise.sublist (List.dedup_sublist _)

theorem member (h : 1 < k) (p : ℕ) :
    p ∈ CRT.bases k ↔ p = least k ∨ p ∈ CRT.bases (rest k) := by
  constructor
  · intro hp
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp (CRT.memBase.mp hp)
    rw [← restored k] at h₂
    rcases h₁.dvd_mul.mp h₂ with he|he
    · exact Or.inl (((Nat.dvd_prime (leastPrime k)).mp
        (h₁.dvd_of_dvd_pow he)).resolve_left h₁.ne_one)
    · exact Or.inr (CRT.memBase.mpr
        (Nat.mem_primeFactors.mpr ⟨h₁,he,(restPos (by omega)).ne'⟩))
  · rintro (rfl|hp)
    · exact leastIn h
    · obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp (CRT.memBase.mp hp)
      exact CRT.memBase.mpr (Nat.mem_primeFactors.mpr ⟨h₁,h₂.trans (restDiv _),by omega⟩)

theorem bases (h : 1 < k) : CRT.bases k = least k :: CRT.bases (rest k) := by
  have hs : least k ∉ CRT.bases (rest k) := by
    intro he
    exact (leastPrime k).coprime_iff_not_dvd.mp (splits (by omega))
      (Nat.mem_primeFactors.mp (CRT.memBase.mp he)).2.1
  apply List.Perm.eq_of_pairwise' (sorted k)
  · refine List.pairwise_cons.mpr ⟨?_,sorted _⟩
    intro p hp
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp (CRT.memBase.mp hp)
    rw [selected h]
    exact Nat.minFac_le_of_dvd h₁.two_le (h₂.trans (restDiv _))
  · refine (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.nodup_cons.mpr
      ⟨hs,List.nodup_dedup _⟩)).mpr ?_
    intro p
    rw [List.mem_cons]
    exact member h p

end Factors
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
