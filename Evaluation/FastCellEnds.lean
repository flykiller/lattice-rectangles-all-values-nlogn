import FastCellLeafMachine
import FastCellStable

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N x l r b k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.Leaf
open Line Line.Fixed Level
variable {T : Mem w}

def fragment (b k : ℕ) := Batch.fragment (address b) k parts

theorem Parameters.keep {d : ℕ} (p : Parameters N x M)
    (ht : Stable M T k d) (hk : 51 < k) : Parameters N x T :=
  ⟨(ht.before (by decide) (by omega)).trans p.sample,
    (ht.before (by decide) (by omega)).trans p.mesh,
    (ht.before (by decide) (by omega)).trans p.radius,
    (ht.before (by decide) (by omega)).trans p.bits,
    (ht.before (by decide) hk).trans p.width⟩

theorem parameters (p : Parameters N x M) (h : SavedBoth N x l r T)
    (ht : ∀ i ≥ 48, T i = M i) : Parameters N x T :=
  ⟨h.sample,(ht _ le_rfl).trans p.mesh,(ht _ (by decide)).trans p.radius,
    (ht _ (by decide)).trans p.bits,(ht _ (by decide)).trans p.width⟩

theorem saved (h : SavedBoth N x l r M) {d : ℕ}
    (ht : Stable M T k d) (hk : 48 ≤ k) : SavedBoth N x l r T := by
  refine ⟨h.toParametersAt.agree (ht.before (by decide) (by omega))
    (ht.before (by decide) (by omega)) (fun _ _ _ ↦ ht.before (by omega) (by omega)),
    h.first.agree (fun _ _ _ ↦ ht.before (by omega) (by omega)),
    h.second.agree (fun _ _ _ ↦ ht.before (by omega) (by omega)),?_,?_,?_⟩
  · rw [ht.before (i:=22) (by decide) (by omega),h.last]
  · rw [ht.before (i:=10) (by decide) (by omega),h.before]
  · rw [ht.before (i:=29) (by decide) (by omega),h.empty]

theorem works (g : Size N w a c) (h : Ready m N s M)
    (p : Parameters N x M) (hc : divisionScale ≤ c) (hx : x < grid N) (hl : l ≤ N.sqrt)
    (hb : 9 ≤ b) (hu : b < 52) (he : (M b).val = l) (hk : 52 ≤ k)
    (hm : k+Batch.depth parts ≤ 2^32) :
    (fragment b k).Works a c m N s M (fun T ↦
      Batch.results T k (values N x l) ∧ Stable M T k (Batch.depth parts)) := by
  have hi := (load p hb hu he).keep (T:=M) hk (fun _ _ _ ↦ rfl)
  rw [← evalParts]
  exact Batch.works _ g h hi (validParts N x l) (inputBound g.large hx hl) (by omega) hm hc

def both := (fragment 32 52).seq (fragment 41 60)

def stem (N e : ℕ) := floorBlock (Level.width N 2) e

def written (N x l r : ℕ) (M : Mem w) : Prop :=
  SavedBoth N x l r M ∧ Batch.results M 52 (values N x (stem N r)) ∧
    Batch.results M 60 (values N x (stem N (l-1)))

theorem pair (g : Size N w a c) (h : Ready m N s M)
    (p : Parameters N x M) (hc : divisionScale ≤ c) (hx : x < grid N)
    (hu : l ≤ N.sqrt+1) (hr : r ≤ N.sqrt) (hb : SavedBoth N x l r M) :
    both.Works a c m N s M (fun T ↦ written N x l r T ∧
      Stable M T 52 (max (Batch.depth parts) (60-52+Batch.depth parts))) := by
  have hs : l-1 ≤ N.sqrt := by omega
  refine (works g h p hc hx ((floorLe _ _).trans hr) (by decide : 9 ≤ 32)
    (by decide) (firstBase hb) le_rfl room).seq ?_
  intro t T ht hu'
  obtain ⟨hj,hf⟩ := hu'
  have hb' := saved hb hf (by decide)
  refine (works g ht (p.keep hf (by decide)) hc hx ((floorLe _ _).trans hs)
    (by decide : 9 ≤ 41) (by decide) (secondBase hb') (by decide : 52 ≤ 60)
    (by decide)).weaken ?_
  intro U hx'
  obtain ⟨he,hz⟩ := hx'
  exact ⟨⟨saved hb' hz (by decide),hz.results hj (by decide) (by simp [values]),he⟩,
    hf.join hz (by decide)⟩

end Cells.Leaf
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
