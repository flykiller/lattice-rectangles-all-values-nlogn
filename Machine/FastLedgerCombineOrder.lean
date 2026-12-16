import FastLedgerCombine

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

def Matches (k i : ℕ) {ps : List ℕ} (u : Tuple k ps) :=
  ∀ j, val (u j) = i % CRT.power k j.val

theorem equal (hd : ps.Nodup) (hs : ∀ p ∈ ps, p ∈ CRT.bases k)
    (u : Tuple k ps) (h : Matches k i u) :
    size k ps = (together k ps hd hs).shape.size ∧
    rank k i ps = ((together k ps hd hs).code u).val := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    let hp := hs p List.mem_cons_self
    let a := Mixed.factor k p hp
    let ht := fun q (hq : q ∈ ps) ↦ hs q (List.mem_cons_of_mem _ hq)
    let hn := (List.nodup_cons.mp hd).2
    let z := u ⟨p,List.mem_cons_self⟩
    let v : Tuple k ps := fun j ↦ u ⟨j.val,List.mem_cons_of_mem _ j.property⟩
    let b := together k ps hn ht
    obtain ⟨hh,hj⟩ := ih hn ht v (fun j ↦ h ⟨j.val,List.mem_cons_of_mem _ j.property⟩)
    have hw : radixAt k p = a.shape.size := (Powers.agreeFactor hp).1
    have hu : digit k i p = (a.code z).val := by
      have hv : val z = i % CRT.power k p := h _
      rw [digit,← hv]
      exact Powers.posUnit (Powers.agreeFactor hp) (pow_pos (CRT.primePower hp).1.pos _) _
    rw [sizeStep,rank,hh,hw,hj,hu,mix,ite_eq_left (a.code z).isLt,ite_eq_left (b.code v).isLt]
    rw [together]
    exact ⟨rfl,rfl⟩

theorem unit (hk : 0 < k) (u : Poles.U k) :
    size k (CRT.bases k) = (Mixed.radix hk).shape.size ∧
      rank k (val u) (CRT.bases k) = ((Mixed.radix hk).code u).val := by
  refine equal (ps:=CRT.bases k) (List.nodup_dedup _) (fun _ hu ↦ hu) (CRT.encode hk u) ?_
  intro j
  have hc := (valCoprime u).of_dvd_right (CRT.primePower j.property).2.2
  rw [CRT.projection hk u j,restrictUnit,dite_eq_left hc]
  exact ZMod.val_natCast _ _

theorem card (hk : 0 < k) : size k (CRT.bases k) = k.totient :=
  (unit hk 1).1.trans (sizeEq hk _)

end Combine
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
