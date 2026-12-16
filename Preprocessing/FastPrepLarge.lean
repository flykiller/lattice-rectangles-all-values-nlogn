import FastPrepPointBounds

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace Frame
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


variable {A : α → Array γ} {e : Codec γ}

theorem Builds.restrict {C : α → Prop} (hc : ∀ x, X.Sound x → C x)
    (h : (X.pull (@Subtype.val α C)).Builds (fun y ↦ v y.val) (fun y ↦ t y.val)) :
    X.Builds v t := by
  obtain ⟨u,L,B,h⟩ := h
  refine ⟨u,L,B,?_⟩
  intro x hs hl w a c s M hb g hr hm
  obtain ⟨r,T,b,hb',ht,hr',hh⟩ :=
    h ⟨x,hc _ hs⟩ ⟨hs.large,hs.room⟩ hl hb g hr ⟨hm.input,hm.data⟩
  exact ⟨r,T,b,hb',ht,hr',hh.input,hh.data⟩

theorem Located.pull (h : X.Located n r) (q : β → α) :
    (X.pull q).Located (fun y ↦ n (q y)) (fun y ↦ r (q y)) := by
  have ext : Extends ((X.pull q).before (fun y ↦ n (q y))) (X.before n) q :=
    advanceTo (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ le_rfl) (fun _ _ _ _ ↦ rfl)
  exact ⟨fun _ hy ↦ h.low _ ⟨hy.large,hy.room⟩,fun _ hy ↦ h.high _ ⟨hy.large,hy.room⟩,
    ext.number h.start⟩

abbrev Large (W : World α) := {x : α // 2^32 ≤ W.N x}

def big (W : World α) := W.pull (fun x : Large W ↦ x.val)

theorem readLarge (h : Num (big W).env (fun x ↦ n x.val)) : Num W.env n := by
  obtain ⟨⟨D,d⟩,p⟩ := World.realize h.val
  apply World.Reads.z
  refine ⟨⟨D,fun x hx ↦ d ⟨x,hx⟩ hx⟩,?_⟩
  intro k hk
  obtain ⟨u,L,C,t⟩ := p k hk
  refine ⟨u,L,C,?_⟩
  intro x hl a c w m s M hc g hr hx
  exact t ⟨x,g.large⟩ hl hc g hr hx

theorem Writer.onLarge (h : Writer (big W) (fun x ↦ xs x.val) (fun x ↦ t x.val)) :
    Writer W xs t := by
  refine ⟨readLarge h.length,?_⟩
  intro β Y q p v l
  let C := fun y ↦ 2^32 ≤ W.N (q y)
  let q' : Subtype C → Large W := fun y ↦ ⟨q y.val,y.property⟩
  have ext : Extends ((Y.pull (@Subtype.val β C)).before (fun y ↦ p y.val)) (Y.before p)
      Subtype.val :=
    advanceTo (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ le_rfl) (fun _ _ _ _ ↦ rfl)
  apply Builds.restrict (C := C) (fun y hy ↦ hy.large.trans (v.size y).le)
  exact h.put (q := q') ⟨fun y ↦ v.size y.val,fun a ↦ v.use (ext.use a)⟩ (l.pull _)

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
