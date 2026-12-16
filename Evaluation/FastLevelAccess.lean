import FastReaderCore
import FastFarCore
import FastRegQuery
import FastLevelIndex
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
variable {N s m b k d D u j : ℕ} {w p : Bool}

open Series (Counted)


theorem pageCEq (T : Box.Store) (z : Build.Shape) :
    pageC T z = ⟨Box.page T z,2⟩ := rfl

theorem planeEq {α : Type} (N n : ℕ) (T : Build.Plane α) (key : VecZ) (a : α) :
    plane N ⟨T,n⟩ key a = ⟨Box.plane N T a key,n+2⟩ := by
  rfl

theorem fetchCEq (A n : ℕ) (t : Box.Rows) (q : OrderCode) :
    fetchC A ⟨t,n⟩ q = ⟨Box.fetch A t q,n+2⟩ := rfl

theorem openBoxEq (N : ℕ) (T : Box.Store) (c : ChartZ) (h : Header) (key : Build.Key) :
    openBox N T c h key = ⟨direct N T c h key,8⟩ := by
  simp only [openBox,pageCEq,planeEq,fetchCEq,direct,Box.getKeys]

theorem gatherEq (N : ℕ) (T : Box.Store) (x : ℤ) (d : ℕ) (v : Plan) :
    (gather N T x d v).data = Level.fetch N T x d v ∧ (gather N T x d v).reads ≤ 8 := by
  cases v <;> simp only [gather,Level.fetch,openBoxEq] <;> decide

theorem accessCost (N : ℕ) (T : Box.Store) (H : Index) (t : BankZ) (s d D e : ℕ) :
    (access N T H t s d D e).reads ≤ 12 := by
  unfold access
  split
  · exact Nat.zero_le _
  · change 4 + (gather N T s (denominator N) (atCell N s d e H)).reads ≤ 12
    exact Nat.add_le_add_left (gatherEq _ _ _ _ _).2 4

theorem leafEq (N s l : ℕ) (T : Cache) :
    leaf N s l T = ⟨Fixed.fetch N T (Nodal.leafKey N (Line.angle N s) l),3⟩ := by
  have hh : leaf N s l T = ⟨Fixed.fetch N T (Short.key N s (denominator N) l),3⟩ := rfl
  have hd : 0 < denominator N := by unfold denominator; positivity
  rw [hh,Short.keyEq N _ hd,Int.cast_natCast]
  rfl

end Rectangles.Analysis.Digits.Fast.Level
