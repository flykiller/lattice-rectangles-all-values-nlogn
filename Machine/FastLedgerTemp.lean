import FastLedgerGroup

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
namespace Temp
variable {xs ys zs : α → List ℤ} {r b : α → ℕ}
variable {F : Codec γ} {f : α → γ}
open Group.Patch

theorem overwrite (h : Writer W (fun x ↦ xs x ++ ys x) t) (u : Writer W zs r)
    (he : ∀ x, (xs x).length = (zs x).length) :
    Writer W (fun x ↦ zs x ++ ys x) (fun x ↦ t x+r x) := by
  refine ⟨h.length.eq (by intro x;rw [List.length_append,List.length_append,he]),?_⟩
  intro β X q p v l
  let src : β → List ℤ := fun y ↦ xs (q y) ++ ys (q y)
  let Y := X.after p src
  have ha : X.Located p (fun y ↦ (src y).length) := by
    refine ⟨l.low,?_,l.start⟩
    intro y hy
    simpa only [src,List.length_append,he] using l.high y hy
  have hu : Extends (Y.before p) (X.before p) id :=
    advanceTo (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ le_rfl)
      (fun _ _ _ hi ↦ Image.outside _ _ _ (Or.inl hi))
  have hz : Y.Located p (fun y ↦ (zs (q y)).length) := by
    refine ⟨fun y hy ↦ l.low y ⟨hy.large,hy.room⟩,?_,hu.number l.start⟩
    intro y hy
    have hh := l.high y ⟨hy.large,hy.room⟩
    rw [List.length_append] at hh
    exact (Nat.add_le_add_left (Nat.le_add_right ..) _).trans hh
  apply Builds.eq (Builds.seq (h.put v ha) (u.put (hu.trans v) hz))
  intro y _ i _ _
  exact congrFun (Layers.replaceLeft (X.data y) (p y) _ _ _ (he (q y))) i

theorem clear (h : Writer W (fun x ↦ World.join (xs x) (ys x)) t) (u : Writer W zs r)
    (he : ∀ x, (xs x).length = (zs x).length) :
    Writer W (fun x ↦ World.join (zs x) (ys x)) (fun x ↦ t x+(1+r x)) := by
  have hw := (Fields.single u.length.val).writer.append u
  exact overwrite (xs:=fun x ↦ ((xs x).length:ℤ)::xs x) (ys:=ys) h hw
    (by intro x; simp [he])

end Temp
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
