import FastLedgerTempRun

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
namespace Axes
open Line.ZTransform
variable {d' e' r l b H A u v z : ℕ} {dir : Bool}

def point (d n h l i : ℕ) := l+d*(i+n*h)
def track (d n k : ℕ) := k%d + d*(k/d/n)
def place (d n k : ℕ) := k/d%n
def atRow (d n r i : ℕ) := point d n (r/d) (r%d) i

theorem split (hl : l < d') (hp : 0 < d') (j : ℕ) :
    (l+d'*j)/d'=j ∧ (l+d'*j)%d'=l := by
  rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hl,zero_add,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hl]
  exact ⟨rfl,rfl⟩

theorem parts (hl : l < d') (hi : i < m) (k : ℕ) :
    track d' m (point d' m k l i) = l + d'*k ∧
    place d' m (point d' m k l i) = i := by
  have hd := split hl (Nat.zero_lt_of_lt hl) (i+m*k)
  have hn := split hi (Nat.zero_lt_of_lt hi) k
  rw [track,place,point,hd.1,hd.2,hn.1,hn.2]
  exact ⟨rfl,rfl⟩

theorem select (hl : l < d') (hi : i < m) (k j : ℕ) :
    atRow d' m (track d' m (point d' m k l i)) j = point d' m k l j := by
  have hd := split hl (Nat.zero_lt_of_lt hl) k
  rw [atRow,(parts hl hi _).1,hd.1,hd.2]

theorem reassemble (hd : 0 < d') (m k : ℕ) :
    atRow d' m (track d' m k) (place d' m k) = k := by
  have h := split (Nat.mod_lt k hd) hd (k/d'/m)
  rw [atRow,track,place,h.1,h.2,point,Nat.mod_add_div,Nat.mod_add_div]

theorem limitPoint (hl : l < d') (hi : i < m) (hk : k < u) :
    point d' m k l i < d'*m*u := by
  have hs : i+m*k < m*u := by
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left m hk)
    rw [Nat.mul_succ];omega
  refine lt_of_lt_of_le ?_ ((Nat.mul_le_mul_left d' hs).trans_eq (Nat.mul_assoc ..).symm)
  rw [point,Nat.mul_succ]
  omega

end Axes
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
