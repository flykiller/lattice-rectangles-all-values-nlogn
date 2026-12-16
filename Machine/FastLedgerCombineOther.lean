import FastLedgerCombineOrder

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

namespace Combine
open Factors
variable {b : α → ℕ} {a' : α → ℕ} {ps : List ℕ}

theorem digitBad (hp : p' ∈ CRT.bases k) (hi : ¬ i.Coprime (CRT.power k p')) :
    digit k i p' = radixAt k p' := by
  apply Powers.posOther (Powers.agreeFactor hp)
  rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec,Nat.gcd_comm]
  exact hi

theorem bad (hs : ∀ p ∈ ps, p ∈ CRT.bases k)
    (hi : ¬ i.Coprime (ps.map (CRT.power k)).prod) : rank k i ps = size k ps := by
  induction ps with
  | nil => simp at hi
  | cons p ps ih =>
    rw [List.map_cons,List.prod_cons,Nat.coprime_mul_iff_right] at hi
    rw [rank,sizeStep,mix]
    by_cases h : i.Coprime (CRT.power k p)
    · rw [ih (fun q hq ↦ hs _ (List.mem_cons_of_mem _ hq)) (fun he ↦ hi ⟨h,he⟩)]
      simp
    rw [digitBad (hs _ List.mem_cons_self) h]
    simp

def count (k : ℕ) := size k (CRT.bases k)
def index (k i : ℕ) := rank k i (CRT.bases k)

theorem failed (hk : 0 < k) (hi : ¬ i.Coprime k) : index k i = count k := by
  apply bad (fun _ h ↦ h)
  rw [show ((CRT.bases k).map (CRT.power k)).prod=k from CRT.product hk]
  exact hi

theorem atUnit (hk : 0 < k) (u : Poles.U k) :
    index k (val u) = Mixed.index (Mixed.tables hk) u := by
  rw [Group.forward]
  exact (unit hk u).2

theorem indexLe (k i : ℕ) : index k i ≤ count k := rankLe ..

theorem equivalent (hk : 0 < k) (hi : i < k) (hj : index k i < count k) :
    ∃ u : Poles.U k, val u = i := by
  have hc : i.Coprime k := by
    by_contra hb
    exact hj.ne (failed hk hb)
  refine ⟨ZMod.unitOfCoprime i hc,?_⟩
  rw [Poles.val,ZMod.coe_unitOfCoprime,ZMod.val_natCast,Nat.mod_eq_of_lt hi]

end Combine
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
