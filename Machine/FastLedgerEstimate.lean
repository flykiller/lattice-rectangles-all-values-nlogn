import FastLedgerRadixRun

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
open Line.ZTransform
namespace Strand
open Spectrum

namespace Estimate

/-- An index supplied as an argument in word 10. Only the unconditional
    bounds of its pointwise value are used to size a whole array. -/
def withIndex (W : World α) (q : β → α) (i : β → ℕ) : World β where
  N y := W.N (q y)
  loaded y m M := W.loaded (q y) m M ∧ 10 < m ∧ M 10 = ((i y:ℤ):Word _)
  keep hk h e := ⟨W.keep hk h.1 e,h.2.1,
    (e 10 (by decide) (Or.inl (by omega))).trans h.2.2⟩

theorem over (W : World α) (q : β → α) (i : β → ℕ) :
    Extends (withIndex W q i) W q := ⟨fun _ ↦ rfl,fun h ↦ h.1⟩

theorem index {i : β → ℕ} (hn : Num W.env n) (hi : ∀ y, i y < n (q y)) :
    Num (withIndex W q i).env i := by
  obtain ⟨d,hd⟩ := (World.realize hn.val).narrow
  apply Field.num (n:=fun _ ↦ 10) _ (Num.const _)
  exact ⟨⟨d,fun y hy ↦ smallNatLe (hd _ hy) (hi y).le⟩,fun _ _ _ _ h ↦ h.2⟩

theorem size (hn : Num W.env n) : ∃ d, ∀ x, 2^32 ≤ W.N x → n x ≤ 2^(d*precision (W.N x)) := by
  obtain ⟨d,hd⟩ := (World.realize hn.val).narrow
  exact ⟨d,fun x hx ↦ by simpa only [Int.natAbs_natCast] using absNat (hd x hx)⟩

theorem column {v : α → ℕ → VecZ} (hn : Num W.env n)
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < n (q y)) →
      V (SeriesWork.env U) (fun y ↦ v (q y) (i y))) :
    ∃ c, ∀ x, 2^32 ≤ W.N x → ∀ i < n x, Bounded (c*precision (W.N x)) (v x i) := by
  let I := {p : α × ℕ // p.2 < n p.1}
  let q : I → α := fun y ↦ y.val.1
  let i : I → ℕ := fun y ↦ y.val.2
  have hi : ∀ y, i y < n (q y) := fun y ↦ y.property
  have hv := step (over W q i) (index hn hi) hi
  obtain ⟨c,hc⟩ := narrowPair (SeriesWork.realize hv.re).narrow (SeriesWork.realize hv.im).narrow
  exact ⟨c,fun x hx j hj ↦ hc ⟨(x,j),hj⟩ hx⟩

end Estimate
end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
