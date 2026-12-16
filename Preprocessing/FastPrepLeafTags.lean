import FastPrepLeafGeo

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 130000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Leaves
open Nodal (orders)
variable {l : ℕ} {a' i' j' k' : α → ℕ} {P' : α → LeafKey}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ WidthProof.factor
  LeafBank.values LeafBank.stored LeafBank.material LeafBank.expCode LeafBank.scaleDepth

variable {tip : α → Tips}

theorem fixedTips : Frame.FixedWidth Codec.tips 9 :=
  (Frame.FixedWidth.flag.pair (Frame.FixedWidth.flag.pair
    (Frame.FixedWidth.unsigned.pair (Frame.FixedWidth.unsigned.pair Frame.FixedWidth.unsigned)))).via _

theorem fields (h : Codec.tips.view W tip) :
    Frame.Fields W (fun x ↦ Codec.tips.pack (tip x)) := by
  have ha : Flag W.env (fun x ↦ (Codec.tags (tip x)).1) := h.1
  have hb : Flag W.env (fun x ↦ (Codec.tags (tip x)).2.1) := h.2.1
  exact (Frame.Fields.single ha).join ((Frame.Fields.single hb).join
    ((Frame.Fields.single (Num.val h.2.2.1)).join
    ((Frame.Fields.single (Num.val h.2.2.2.1)).join (Frame.Fields.single (Num.val h.2.2.2.2)))))

def move (b : Bool) (t : Tips) (i : ℕ) := if b then extendTips t i else t

theorem moveView {b : α → Bool} (h : Codec.tips.view W tip) (hb : Flag W.env b)
    (hi : Num W.env i') : Codec.tips.view W (fun x ↦ move (b x) (tip x) (i' x)) := by
  have u : Flag W.env (fun x ↦ (Codec.tags (tip x)).1) := h.1
  have v : Flag W.env (fun x ↦ (Codec.tags (tip x)).2.1) := h.2.1
  have a : Num W.env (fun x ↦ (Codec.tags (tip x)).2.2.1) := h.2.2.1
  have s : Num W.env (fun x ↦ (Codec.tags (tip x)).2.2.2.1) := h.2.2.2.1
  have t : Num W.env (fun x ↦ (Codec.tags (tip x)).2.2.2.2) := h.2.2.2.2
  have zero := Num.const (E := W.env) 0
  refine ⟨(Z.select hb (Z.const 1) u).eq ?_,(Z.select hb u v).eq ?_,
    (Num.select hb (Num.select u a hi) a).eq ?_,
    (Num.select hb (Num.select u (Num.select v s hi) zero) s).eq ?_,
    (Num.select hb (Num.select u hi zero) t).eq ?_⟩
  all_goals
    intro x
    obtain ⟨t',ht⟩ : ∃ t', tip x = t' := ⟨_,rfl⟩
    obtain ⟨b',hb'⟩ : ∃ b', b x = b' := ⟨_,rfl⟩
    cases t' <;> cases b' <;> simp [ht,hb',move,Codec.tags,extendTips]

theorem update (g : Data W P') (h : Codec.tips.view W tip) (hi : Num W.env i') :
    Frame.Fields W (fun x ↦ Codec.tips.pack
      (Short.update (W.N x) (P' x) (i' x) (tip x))) := by
  have a := hi.add (Num.const 1)
  exact fields (moveView h (near g a) a)

end Leaves
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
