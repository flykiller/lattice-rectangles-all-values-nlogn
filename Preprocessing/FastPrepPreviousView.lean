import FastPrepStreamPrior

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
variable {e : Codec γ} {A : α → Array γ}


namespace Plan
variable {q : β → Item A} {idx : β → ℕ}

theorem previousView (pl : X.Plan n e A) (hf : FixedWidth e k)
    (hs : SmallItems (X.before n) e A)
    (hi : Num ((X.ItemWorld n e A).pull q).env idx)
    (hk : ∀ y, (q y).2.val = idx y+1) (hl : ∀ y, idx y < (A (q y).1).size) :
    e.view ((X.ItemWorld n e A).pull q)
      (fun y ↦ (A (q y).1)[idx y]'(hl y)) := by
  let pos := fun y ↦ n (q y).1+1+(A (q y).1).size+e.offset (A (q y).1) (idx y)
  apply e.load (n := pos)
  have ext := valueView (X := X) (n := n) (e := e) (A := A)
  have ha := World.pullNum (ext.number pl.start) q
  have hb := World.pullNum (ext.number pl.size) q
  have hp : Num ((X.ItemWorld n e A).pull q).env pos := by
    apply (((ha.add (Num.const 1)).add hb).add (hi.mul (Num.const k))).eq
    intro y
    unfold pos
    rw [hf.offset _ (hl y).le]
    rfl
  obtain ⟨D,d⟩ := hs
  refine ⟨hp,⟨D,fun y hy ↦ d _ hy _ (hl y)⟩,?_⟩
  intro y m w M hx i z he
  obtain ⟨hy,rfl,ht,_,hm⟩ := hx
  have hh := pl.low (q y).1 ⟨hy.large,hy.room⟩
  have hg := (List.getElem?_eq_some_iff.mp he).choose
  have hu : pos y+i < position n e A (q y) := by
    rw [position,hk y,Image.offsetNext e (hl y)]
    unfold pos
    omega
  refine ⟨hu.trans_le ht,?_⟩
  have hv : base (X.N (q y).1) ≤ pos y+i := hh.trans (by unfold pos; omega)
  rw [hm _ hv hu]
  apply congrArg (fun z : ℤ ↦ (z:Word w))
  change (X.data (q y).1).linked _ _ _ (q y).2.val _ = _
  rw [hk y]
  exact Image.prior _ _ _ (by rw [← hk y]; exact (q y).2.isLt) he
end Plan
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
