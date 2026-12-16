import FastTapeGenPrograms
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape
namespace Gen

open Nodal (orders)
-- The b and z slots are the current exponent and midpoint. Their
-- admissibility follows from the actual search at every iteration.
def valid (n N b : ℕ) (z : ℤ) := b ≤ 90*Width.scale n N+1 ∧ |z| ≤ 16*(2:ℤ)^b+1

def covered (n N d : ℕ) (v : PairZ) :=
  let u := Width.sizeArg n N v
  let b := Width.places n N d v
  (∀ i < Nat.clog 2 (u.bound+1), valid n N i 0) ∧
  ∀ z : ℤ, -((16*2^b:ℕ):ℤ)-1 ≤ z → z ≤ ((16*2^b:ℕ):ℤ)+1 → valid n N b z

theorem coverage {v : PairZ} {d : ℕ} (h : Width.InverseFits n N d v) :
    covered n N d v := by
  constructor
  · intro j hj
    exact ⟨hj.le.trans h.scaleTest.steps,by rw [abs_zero]; positivity⟩
  · intro z hl hr
    refine ⟨h.scaleTest.result,?_⟩
    push_cast at hl hr
    rw [abs_le]
    constructor
    · rw [neg_add,← sub_eq_add_neg]; exact hl
    · exact hr

theorem allInputs (hn : n = orders) (ha : a ≤ precision N)
    (hi : i ≤ 514*Short.radius N) (hj : j ≤ 514*Short.radius N) (hk : k ≤ N.sqrt)
    (t : Fin n) :
    let v := coord n N a i j k t.val
    valid n N 0 0 ∧ covered n N (denom N) v ∧ covered n N (denom N^2) (square v) := by
  have hpos : 0 < n := hn.symm ▸ Fixed.sizePos
  have hh := Width.entryFits (Width.coordCap hpos ha hi hj hk t.val)
  exact ⟨⟨Nat.zero_le _,by norm_num⟩,coverage hh.plain,coverage hh.squared⟩

def Bounds (n N C : ℕ) :=
  (Width.allCost (fun _ _ => C*(precision N+1)^2) n N ≤ Width.totalFactor n C 2*N) ∧
  (Width.allCost (fun _ _ => C*(precision N+1)^3) n N ≤ Width.totalFactor n C 3*N) ∧
  ∀ a ≤ precision N, ∀ i ≤ 514*Short.radius N, ∀ j ≤ 514*Short.radius N,
    ∀ k ≤ N.sqrt, ∀ t : Fin n,
    let v := coord n N a i j k t.val
    valid n N 0 0 ∧ covered n N (denom N) v ∧ covered n N (denom N^2) (square v)

theorem allChecks (hn : n = orders) (minimum : ℕ) :
    ∃ code A B C, minimum < A ∧ Sim n code A B C ∧ ∀ N, 2^32 ≤ N → Bounds n N C := by
  obtain ⟨p,A,B,C,hA,hp⟩ := programs hn minimum
  refine ⟨p,A,B,C,hA,hp,fun N hN => ⟨?_,?_,?_⟩⟩
  · exact Width.polynomial hn hN (fun _ _ => le_rfl)
  · exact Width.polynomial hn hN (fun _ _ => le_rfl)
  · exact fun _ ha _ hi _ hj _ hk t => allInputs hn ha hi hj hk t
