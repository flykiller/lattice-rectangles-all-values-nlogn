import FastPrepSearchState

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


namespace Search
open Cells.Setup.Frame
variable {ι : Type} {E : α → ι → ℤ}
variable {t' : α → Array VecZ} {check : α → VecZ → Bool}
variable {d' a' b' i' j' : α → ℕ}
variable {test : VecZ → Bool} {D : Array VecZ} {a b d l : ℕ}

def encode (l d : ℕ) (s : Bounds) := (l+1)*((l+1)*d+s.1)+s.2

def decode (l z : ℕ) : Bounds := (z/(l+1)%(l+1),z%(l+1))

def counter (l z : ℕ) := z/(l+1)/(l+1)

theorem unpack {s : Bounds} (hs : Valid l s) (d : ℕ) :
    decode l (encode l d s) = s ∧ counter l (encode l d s) = d := by
  have ha : s.1 < l+1 := Nat.lt_succ_of_le (hs.1.trans hs.2)
  have hb : s.2 < l+1 := Nat.lt_succ_of_le hs.2
  simp only [decode,counter,encode,Nat.mul_add_div (Nat.succ_pos _),
    Nat.mul_add_mod,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb,Nat.add_zero,Prod.mk.eta,and_self]

def depth (D : Array VecZ) := Nat.clog 2 (D.size+1)
def word (test : VecZ → Bool) (D : Array VecZ) (i : ℕ) :=
  encode D.size (depth D-i) (walk test D i)

theorem extract (test : VecZ → Bool) (D : Array VecZ) (i : ℕ) :
    decode D.size (word test D i) = walk test D i ∧
    counter D.size (word test D i) = depth D-i :=
  unpack (valid test D i) _

theorem rank (test : VecZ → Bool) (D : Array VecZ) :
    (decode D.size (word test D (depth D))).1 = Box.rank test D := by
  rw [(extract ..).1]
  exact correct test D _ (0,D.size)

def ceiling (l : ℕ) := encode l (Nat.clog 2 (l+1)) (l,l)

theorem small (test : VecZ → Bool) (D : Array VecZ) (i : ℕ) :
    word test D i ≤ ceiling D.size :=
  have t := valid test D i
  Nat.add_le_add (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (t.1.trans t.2))) t.2

end Search
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
