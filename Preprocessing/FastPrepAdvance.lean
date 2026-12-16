import FastPrepRepeat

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

abbrev Step (d : α → ℕ) := Σ x, Fin (d x)

def stage (X : Frame α) (d : α → ℕ) (S : α → ℕ → Image) : Frame (Step d) :=
  ⟨fun y ↦ X.N y.1,fun y ↦ X.space y.1,fun y ↦ S y.1 y.2⟩

def guards (X : Frame α) (d : α → ℕ) (S : α → ℕ → Image) :=
  X.stage (fun x ↦ d x+1) S

def active (d : α → ℕ) (y : Step (fun x ↦ d x+1)) := y.2.val < d y.1

def nextImage (d : α → ℕ) (S : α → ℕ → Image) (y : Step d) := S y.1 (y.2.val+1)
def prices (d : α → ℕ) (cost : α → ℕ → ℕ) (y : Step d) := cost y.1 y.2

def invariant (X : Frame α) (S : α → ℕ → Image) (x : α) (i : ℕ) (M : Mem w) :=
  (X.change (fun y ↦ S y i)).Matches x M

theorem rate (guard body : Fragment) (a c : ℕ) {i j k t : ℕ}
    (ht : t+1+i ≤ j) (hb : k ≤ body.cost a c*t) :
    k+guard.cost a c+3+(repeatCode guard body).cost a c*i ≤
      (repeatCode guard body).cost a c*j := by
  apply le_trans _ (Nat.mul_le_mul_left _ ht)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
  have hl := Nat.mul_le_mul_right t
    (show body.cost a c ≤ (repeatCode guard body).cost a c by simp only [repeatCode]; omega)
  simp only [repeatCode] at hl ⊢
  omega

theorem advance (hg : (X.guards d S).Checks (active d) guard L C)
    (hb : (X.stage d S).Performs (nextImage d S) (prices d cost) body R D)
    (hs : X.Sound x) (hl : max L R ≤ X.N x)
    (he : ∀ i < d x, cost x i + 1 + uses x i ≤ uses x (i+1))
    (hc : max C D ≤ c) (g : Size (X.N x) w a c) :
    Advances (X.space x) (X.N x) (d x) ((repeatCode guard body).cost a c)
      (body.code a c ⋆ₘ guard.code a c) (uses x) (X.invariant (w := w) S x) := by
  intro i hi s M hr hm
  let y : Step d := ⟨x,i,hi⟩
  let z : Step (fun x ↦ d x+1) := ⟨x,i+1,Nat.succ_lt_succ hi⟩
  obtain ⟨r,T,k,hk,hk',hr',hm'⟩ := hb y ⟨hs.large,hs.room⟩ (le_of_max_le_right hl)
    (le_of_max_le_right hc) g hr ⟨hm.input,hm.data⟩
  obtain ⟨u,U,j,hj,hj',hu,hv,ht⟩ := hg z ⟨hs.large,hs.room⟩ (le_of_max_le_left hl)
    (le_of_max_le_left hc) g hr' ⟨hm'.input,hm'.data⟩
  have hh := rate guard body a c (he i hi) hk'
  refine ⟨u,U,_,hk.seq hj,?_,hu,⟨hv.input,hv.data⟩,ht⟩
  exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl hj') le_rfl) le_rfl) hh

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
