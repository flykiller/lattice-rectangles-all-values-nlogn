import FastLedgerPowerRun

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
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}

namespace Combine
open Factors
variable {b : α → ℕ} {a' : α → ℕ} {ps : List ℕ}

def radixAt (k p : ℕ) := Powers.width p (CRT.power k p)
def size (k : ℕ) (ps : List ℕ) := (ps.map (radixAt k)).prod
def digit (k i p : ℕ) := Powers.position p (CRT.power k p) (i % CRT.power k p)

def mix (a b u v : ℕ) := if u < a then (if v < b then v+b*u else a*b) else a*b

def rank (k i : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => mix (radixAt k p) (size k ps) (digit k i p) (rank k i ps)

theorem sizeStep (k p : ℕ) (ps : List ℕ) :
    size k (p :: ps) = radixAt k p * size k ps := rfl

theorem mixLe (a b u v : ℕ) : mix a b u v ≤ a*b := by
  unfold mix
  split_ifs with h g
  · have hh := Nat.mul_le_mul_left b h
    rw [Nat.mul_succ,mul_comm b a] at hh
    omega
  · exact le_rfl
  · exact le_rfl

theorem rankLe (k i : ℕ) (ps : List ℕ) : rank k i ps ≤ size k ps := by
  cases ps with
  | nil => exact Nat.zero_le _
  | cons p ps => rw [rank,sizeStep]; exact mixLe ..

theorem limit (k : ℕ) : size k (CRT.bases k) ≤ k+1 := by
  by_cases hk : k=0
  · subst k
    simp [size,CRT.bases]
  refine le_trans ?_ ((CRT.product (Nat.pos_of_ne_zero hk)).le.trans (Nat.le_succ k))
  exact List.prod_le_prod (fun _ _ ↦ Powers.short ..)

theorem dropped (k j : ℕ) : size k ((CRT.bases k).drop j) ≤ k+1 := by
  have he (p : ℕ) (hp : p ∈ CRT.bases k) : 0 < radixAt k p := by
    obtain ⟨hu,hv,_⟩ := CRT.primePower hp
    have hh := Nat.one_lt_pow hv.ne' hu.one_lt
    exact Nat.sub_pos_of_lt (Nat.div_lt_self (pow_pos hu.pos _) hu.one_lt)
  have hz : 0 < (((CRT.bases k).map (radixAt k)).take j).prod := by
    apply List.prod_pos
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ha)
    exact he _ hp
  refine le_trans ?_ (limit k)
  rw [size,List.map_drop,size,← List.prod_take_mul_prod_drop ((CRT.bases k).map (radixAt k)) j]
  exact Nat.le_mul_of_pos_left _ hz

end Combine
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
