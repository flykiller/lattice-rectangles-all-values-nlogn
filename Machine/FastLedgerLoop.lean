import FastLedgerLayer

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
namespace Layers
variable {xs ys : α → List ℤ} {idx size : α → ℕ}
variable {F : Codec γ} {A : α → ℕ → γ} {D : α → ℕ → ℕ}

def usage (F : Codec γ) (A : α → ℕ → γ) (D : α → ℕ → ℕ) (x : α) (j : ℕ) :=
  ∑ i ∈ range j, (price F A D x i + 1)

def time (F : Codec γ) (size : α → ℕ) (A : α → ℕ → γ) (D : α → ℕ → ℕ) (t : α → ℕ) (x : α) :=
  (1+(t x+t x+1)+1)+(usage F A D x (size x)+1)

def image (F : Codec γ) (size : α → ℕ) (A : α → ℕ → γ) (x : α) :=
  pair (size x) (F.pack (A x (size x)))

theorem Plan.start (h : Plan W F size A D)
    (s : Emits W (fun x ↦ F.pack (A x 0)) t) :
    Writer W (fun x ↦ pair 0 (F.pack (A x 0))) (fun x ↦ 1+(t x+t x+1)+1) := by
  obtain ⟨c,hc⟩ := h.small
  have hw : Writer W (fun x ↦ F.pack (A x 0)) t := by
    refine ⟨h.width,?_⟩
    intro β Y q p v l
    exact s.put v l (Limited.move (W:=W) (xs:=fun x ↦ F.pack (A x 0))
      ⟨c,fun x hx ↦ hc x hx _ (Nat.zero_le _)⟩ v.size)
  exact (Fields.single (Z.const 0)).writer.join (hw.join hw)

theorem Plan.length (h : Plan W F size A D) (x : α) :
    (image F size A x).length = footprint F A x := by
  rw [image,sizeEq,h.same _ _ le_rfl];rfl

theorem Plan.save (h : Plan (X.before n) F size A D)
    (s : Emits (X.before n) (fun x ↦ F.pack (A x 0)) t)
    (l : X.Located n (fun x ↦ (image F size A x).length)) :
    X.Saves n (image F size A) (time F size A D t) := by
  have ht : X.Located n (footprint F A) := by
    rw [← funext h.length]
    exact l
  have hs : X.Located n (fun x ↦ (pair 0 (F.pack (A x 0))).length) := by
    simp only [sizeEq]
    exact ht
  apply Frame.Builds.seq ((h.start s).save hs)
  apply Frame.loop (d:=size) (S:=process X n F A) (cost:=price F A D) (uses:=usage F A D)
    (fun _ => rfl) (h.test ht) (h.one ht)
  intro x _ i _
  rw [usage,usage,Finset.sum_range_succ,Nat.add_comm]

theorem Plan.writer (h : Plan W F size A D)
    (s : Emits W (fun x ↦ F.pack (A x 0)) t) :
    Writer W (image F size A) (time F size A D t) := by
  refine ⟨(((Num.const 3).add h.width).add h.width).eq (fun x => (h.length x).symm),?_⟩
  intro β Y q p v l
  exact (h.extend v).save (s.extend v) l

theorem Plan.timeEq (h : Plan W F size A D) (t : α → ℕ) (x : α) :
    time F size A D t x = 2*t x+4+(∑ i ∈ range (size x), D x i)+
      size x*(2*(F.pack (A x 0)).length+4) := by
  have he : usage F A D x (size x) =
      ∑ i ∈ range (size x), (D x i + (2*(F.pack (A x 0)).length+4)) := by
    apply sum_congr rfl
    intro i hi
    rw [price,h.same _ _ (mem_range.mp hi)];omega
  rw [time,he,sum_add_distrib,sum_const,card_range,smul_eq_mul]
  omega

end Layers
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
