import FastLedgerPatchSite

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

namespace Patch
variable {xs ys : α → List ℤ} {idx size loc : α → ℕ} {value : α → ℤ}
variable {F : Codec γ} {A : α → ℕ → γ} {J : α → ℕ → ℕ} {B : α → ℕ → ℤ}

namespace Site
variable (h : Site X n xs)
include h

theorem jump (hd : Num (X.before n).env size) (hi : ∀ x, idx x ≤ size x) :
    (phase X n idx xs).Builds (phase X n (fun x ↦ idx x+1) xs).data (fun _ ↦ 1) := by
  have v := h.before idx
  have ht := (h.count hd hi).add (Num.const 1)
  have he : (phase X n idx xs).Address (fun x ↦ n x+1) := by
    intro x hx
    have hs : X.Sound x := ⟨hx.large,hx.room⟩
    have hl := h.loc.low x hs
    have hu := h.loc.high x hs
    change base (X.N x) ≤ n x+1 ∧ n x+1 < X.space x
    omega
  apply Builds.eq (Frame.write he ((v.number h.loc.start).add (Num.const 1)) ht.val)
  intro x _ i _ _
  exact congrFun (tick ..) i

theorem change (hj : Num (phase X n idx xs).world.env loc)
    (hv : Z (phase X n idx xs).world.env value)
    (ha : ∀ x, applied (xs x) (ys x) (loc x) (value x)) :
    (phase X n idx xs).Builds (phase X n idx ys).data (fun _ ↦ 1) := by
  have v := h.before idx
  have he : (phase X n idx xs).Address (fun x ↦ n x+2+loc x) := by
    intro x hx
    have hs : X.Sound x := ⟨hx.large,hx.room⟩
    have hl := h.loc.low x hs
    have hu := h.loc.high x hs
    have ht := (ha x).1
    change base (X.N x) ≤ n x+2+loc x ∧ n x+2+loc x < X.space x
    omega
  apply Builds.eq (Frame.write he (((v.number h.loc.start).add (Num.const 2)).add hj) hv)
  intro x _ i _ _
  exact congrFun (put _ _ _ (ha x)) i

theorem advance (hd : Num (X.before n).env size) (hi : ∀ x, idx x ≤ size x)
    (hj : Num (phase X n idx xs).world.env loc)
    (hv : Z (phase X n idx xs).world.env value)
    (ha : ∀ x, applied (xs x) (ys x) (loc x) (value x)) :
    (phase X n idx xs).Builds (phase X n (fun x ↦ idx x+1) ys).data (fun _ ↦ 2) := by
  have g : Site X n ys := by
    refine ⟨h.loc.low,?_,h.loc.start⟩
    intro x hx
    rw [(ha x).2,List.length_set]
    exact h.loc.high _ hx
  exact Builds.seq (h.change hj hv ha) (g.jump hd hi)

end Site
end Patch
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
