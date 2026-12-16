import FastPrepOrderSpace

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
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Pages
open Line.Build Cells.Setup.Frame
variable {δ : Type} {e : Codec γ} {y₀ : γ} {a' b' i' j' : α → ℕ}
variable {z : α → Build.Shape} {k' : α → Key} {u' : α → VecZ}
variable {b K L H M' : ℕ}

variable {s : Build.Shape} {u : VecZ} {flip slope : Bool}
open Sorting

theorem shapeRate {t : ℕ} (h : t ≤ K*L) (hl : 1 ≤ L) :
    shapeTime N t ≤ (K+9)*(dimCount N*(dimCount N*L)) := by
  have hh : 1 ≤ dimCount N := by unfold dimCount; omega
  have hu : t+1 ≤ (K+1)*L := by rw [Nat.succ_mul]; omega
  have hp := Cubes.timeStep hh hl hu
  exact Cubes.timeStep hh (Nat.mul_pos hh hl) hp

namespace Aux

def seqFactor := 590*576+1
def factor := seqFactor + 3*(seqFactor+seqFactor+9)*192+1
def bound := (factor+9)*100

theorem precisionRad (N : ℕ) : precision N ≤ 10*Line.rad N := by
  have ht := Nat.lt_two_pow_self (n := (precision N+9)/10)
  unfold Line.rad
  omega

theorem firstRate {p r : ℕ} (hr : 1 ≤ r) (hp : p ≤ 10*r) :
    (p+3*(192*r^2)+4)*(3*(192*r^2))+1 ≤ seqFactor*r^4 := by
  have hx : r ≤ r^2 := by simpa only [pow_one] using Nat.pow_le_pow_right hr (by decide : 1 ≤ 2)
  have hc : p+3*(192*r^2)+4 ≤ 590*r^2 := by omega
  apply (Nat.add_le_add (Nat.mul_le_mul_right _ hc) (one_le_pow₀ (n := 4) hr)).trans
  unfold seqFactor
  exact le_of_eq (by ring)

theorem secondRate {r t : ℕ} (hr : 1 ≤ r) (ht : t ≤ seqFactor*r^4) :
    t+3*(t+t+9)*(192*r^2)+1 ≤ factor*r^6 := by
  have hh : 1 ≤ r^4 := one_le_pow₀ hr
  have hc := Nat.pow_le_pow_right hr (by decide : 4 ≤ 6)
  have hm : t+t+9 ≤ (seqFactor+seqFactor+9)*r^4 := by rw [add_mul,add_mul]; omega
  apply (Nat.add_le_add (Nat.add_le_add (ht.trans (Nat.mul_le_mul_left _ hc))
    (Nat.mul_le_mul_right (192*r^2) (Nat.mul_le_mul_left 3 hm))) (hh.trans hc)).trans
  unfold factor
  exact le_of_eq (by ring)

theorem chargeRate (N : ℕ) : charge N ≤ factor*Line.rad N^6 := by
  have hr : 1 ≤ Line.rad N := Nat.one_le_pow _ _ (by decide)
  exact secondRate hr (firstRate hr (precisionRad N))

theorem totalBound (hn : 2^32 ≤ N) : total N ≤ bound*N := by
  have hr : 1 ≤ Line.rad N := Nat.one_le_pow _ _ (by decide)
  have hx := shapeRate (N := N) (chargeRate N) (one_le_pow₀ hr)
  have hd : dimCount N ≤ 2*precision N+69 := by unfold dimCount; omega
  have hl := (Nat.mul_le_mul_right (Line.rad N^3) hd).trans (Line.leafDamping hn)
  apply hx.trans
  rw [bound,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ = (dimCount N*Line.rad N^3)^2 := by ring
    _ ≤ (10*N.sqrt)^2 := Nat.pow_le_pow_left hl _
    _ = 100*(N.sqrt*N.sqrt) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le N)

theorem family : BSize.Family layout all :=
  ⟨total,((LogWidth.fixed bound).mul BSize.identity).ofBound (fun _ h ↦ totalBound h),
    fun N _ ↦ packed N⟩

end Aux
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
