import FastArenaLoop

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc World SeriesWork Cells.Setup.Frame
namespace Arena
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}


structure Request (e : Codec ℕ) where
  N : ℕ
  space : ℕ
  data : Image
  room : endAt e N ≤ space

def frame (e : Codec ℕ) : Frame (Request e) :=
  ⟨Request.N,Request.space,Request.data⟩

def readyFrame (e : Codec ℕ) := store (frame e).rooted e

def beginAt (hm : endAt e N ≤ m) (M : Mem w) : Request e :=
  ⟨N,m,fun i ↦ ((M i).val:ℤ),hm⟩

theorem floor (e : Codec ℕ) (N : ℕ) : divisionSpace N ≤ endAt e N := Nat.le_add_right _ _

theorem sound (hn : 2^32 ≤ N) (hm : endAt e N ≤ m) (M : Mem w) :
    (frame e).Sound (beginAt hm M) := ⟨hn,(floor e _).trans hm⟩

theorem agrees (hm : endAt e N ≤ m) (h : Blank N M) :
    (frame e).Matches (beginAt hm M) M := by
  refine ⟨h.1,?_⟩
  intro i _ _
  change M i = (((M i).val:ℤ):Word w)
  rw [Int.cast_natCast,castVal]

theorem room (e : Codec ℕ) : Room (frame e).rooted e := fun x _ ↦ x.room

theorem loaded (b : Tapes.Bound e) : Tapes.Present (readyFrame e).world e :=
  (room e).installed b

theorem gridLoaded (e : Codec ℕ) : Cubes.Grid (readyFrame e).world :=
  (room e).grid (frame e).rootSaved

theorem Recipe.build (h : Recipe e) :
    (frame e).Builds (readyFrame e).data (fun x ↦ (x.N+1)*precision x.N) := by
  apply (Full.rootBudget (frame e)).next
  exact ((room e).place h (frame e).rootSaved).bound
    (fun x _ => Nat.mul_le_mul_right _ (Nat.le_succ x.N))

def InMemory (e : Codec ℕ) (N : ℕ) (T : Mem w) :=
  T 9 = (N:Word w) ∧ ∀ i (z : ℤ), (e.pack N)[i]? = some z → T (start N+i) = (z:Word w)

theorem contents (hm : endAt e N ≤ m) (hn : 2^32 ≤ N)
    (h : (readyFrame e).Matches (beginAt hm M) T) : InMemory e N T := by
  let x := beginAt hm M
  have hx : (readyFrame e).Sound x := ⟨hn,(floor _ _).trans hm⟩
  have hc := (room e).written
  refine ⟨h.input,?_⟩
  intro i z he
  have hu : i < (e.pack N).length := (List.getElem?_eq_some_iff.mp he).choose
  have hl := (separation hn).2.2.2.1
  unfold endAt at hm
  have hb : (readyFrame e).data x (start N+i) = z := hc.same x hx i z he
  exact (h.data (start N+i) (by change base N ≤ _; omega) (by change _ < m; omega)).trans
    (congrArg (fun y : ℤ ↦ (y:Word w)) hb)

end Arena
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
