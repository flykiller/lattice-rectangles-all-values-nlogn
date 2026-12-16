import FastLedgerPatchPlan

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

def fee (t d : ℕ) := 1+t+1+(3*d+1)

theorem Plan.save (h : Plan (X.before n) F size A) (l : X.Located n (space F A))
    (hw : Writer (X.before n) (fun x ↦ F.pack (A x 0)) t) :
    X.Saves n (fun x ↦ words (size x) (F.pack (A x (size x)))) (fun x ↦ fee (t x) (size x)) := by
  let Y := phase X n (fun _ ↦ 0) (fun x ↦ F.pack (A x 0))
  have g : Y.CanTest size (process X n F A) := by
    let β := Step (fun x => size x+1)
    let q := (Sigma.fst : β → α)
    let idx := fun y : β => y.2.val
    have hi (y : β) : idx y ≤ size (q y) := Nat.le_of_lt_succ y.2.isLt
    have u := h.extend (Layers.basePull X n q)
    exact (u.edge (l.pull q) hi).test u.count hi
  have b : (Y.stage size (process X n F A)).Builds (nextImage size (process X n F A)) (fun _ ↦ 2) := by
    let β := Step size
    let q := (Sigma.fst : β → α)
    let idx := fun y : β => y.2.val
    have hi (y : β) : idx y < size (q y) := y.2.isLt
    have u := h.extend (Layers.basePull X n q)
    have f := u.edge (l.pull q) (fun y ↦ (hi y).le)
    have hv := f.before idx
    have ht := f.count u.count (fun y ↦ (hi y).le)
    obtain ⟨_,_,hj,hz,ha⟩ := u.move hv ht hi ⟨_,f.span idx (u.range (fun y ↦ (hi y).le))⟩
    exact f.advance u.count (fun y ↦ (hi y).le) hj hz ha
  have e := loopFixed (S:=process X n F A) (t:=fun _ => 2) (fun _ ↦ rfl) g b
  have s := (Fields.single (Z.const 0)).writer.join hw
  exact Builds.seq (s.save l) e

theorem Plan.write (h : Plan W F size A) (hw : Writer W (fun x ↦ F.pack (A x 0)) t) :
    Writer W (fun x ↦ words (size x) (F.pack (A x (size x)))) (fun x ↦ fee (t x) (size x)) := by
  refine ⟨(hw.length.add (Num.const 2)).eq (fun x ↦ by
    unfold words;rw [List.length_cons,List.length_cons,h.same x _ le_rfl]),?_⟩
  intro β Y q p v l
  have hs : Y.Located p (space F (fun y ↦ A (q y))) := by
    refine ⟨l.low,?_,l.start⟩
    intro y hy
    have hb := l.high y hy
    rw [words,List.length_cons,List.length_cons,h.same _ _ le_rfl] at hb
    exact hb
  exact (h.extend v).save hs (hw.extend v)

end Patch
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
