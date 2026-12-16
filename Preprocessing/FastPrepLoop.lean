import FastPrepAdvance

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

namespace Frame
variable {d : α → ℕ} {S : α → ℕ → Image} {cost uses : α → ℕ → ℕ}
  {guard body : Fragment} {L R C D : ℕ}

def CanTest (X : Frame α) (d : α → ℕ) (S : α → ℕ → Image) :=
  Z (X.guards d S).world.env (fun y ↦ if y.2.val < d y.1 then 1 else 0)

theorem loop (h0 : ∀ x, S x 0 = X.data x) (h : X.CanTest d S)
    (step : (X.stage d S).Builds (nextImage d S) (prices d cost))
    (he : ∀ x, X.Sound x → ∀ i < d x, cost x i + 1 + uses x i ≤ uses x (i+1)) :
    X.Builds (fun x ↦ S x (d x)) (fun x ↦ uses x (d x)+1) := by
  obtain ⟨guard,L,C,hg⟩ := check (X := X.guards d S)
    (b := fun y ↦ y.2.val < d y.1) h
  obtain ⟨body,R,D,hb⟩ := step
  refine ⟨repeatCode guard body,max L R,max C D,?_⟩
  intro x hs hl w a c s M hc g hr hm
  let y : Step (fun x ↦ d x+1) := ⟨x,0,Nat.succ_pos _⟩
  have hy : (X.guards d S).Matches y M := by
    refine ⟨hm.input,?_⟩
    intro i hi hx
    change M i = (S x 0 i:Word w)
    rw [h0,hm.data _ hi hx]
  obtain ⟨r,T,k,hk,hk',hr',hm',ht⟩ := hg y ⟨hs.large,hs.room⟩
    (le_of_max_le_left hl) (le_of_max_le_left hc) g hr hy
  have ha := advance hg hb hs hl (he x hs) hc g
  obtain ⟨u,U,j,hj,hj',hu,hv⟩ := repeatFrom ha (Nat.zero_add (d x)) hr' ⟨hm'.input,hm'.data⟩ ht
  refine ⟨u,U,_,hk.seq hj,?_,hu,hv.input,hv.data⟩
  have hh : k+1 ≤ (repeatCode guard body).cost a c := by simp only [repeatCode]; omega
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem loopFixed (h0 : ∀ x, S x 0 = X.data x) (h : X.CanTest d S)
    (step : (X.stage d S).Builds (nextImage d S) (fun y ↦ t y.1)) :
    X.Builds (fun x ↦ S x (d x)) (fun x ↦ (t x+1)*d x+1) := by
  apply loop (cost := fun x _ ↦ t x) (uses := fun x i ↦ (t x+1)*i) h0 h step
  intro x _ i _
  rw [Nat.mul_succ,Nat.add_comm]

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
