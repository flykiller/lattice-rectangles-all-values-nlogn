import FastLevelBuild
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s m b k d D u j : ℕ} {w p : Bool}

open Finset
def capacity (T : BankZ) := ∑ i ∈ range T.size, (T.getD i #[]).size

theorem stageCapacity (A : ℕ → Weights) (b k N d D : ℕ) (w p : Bool) (R : ReadZ)
    (C : ChildZ) :
    capacity (stage A b k N d D w p R C) = localSlots N d := by
  let f := roll A b k N d D (localSize N d) w p R C
  have hs (i : ℕ) : (rolled A b k N d D (localSize N d) w p R C (i+1)).size =
      16*N.sqrt*localSize N d := by rw [Transfer.rolled,Transfer.roll,Array.size_ofFn]
  rw [stage,fillEq,capacity,scanSize]
  rw [sum_range_succ']
  have hh (i : ℕ) (hi : i ∈ range (N.sqrt/d)) :
      ((Line.scan #[] f (N.sqrt/d)).getD (i+1) #[]).size = 16*N.sqrt*localSize N d := by
    rw [scanEq (#[] : RowZ) f (Transfer.rolled A b k N d D (localSize N d) w p R C)
      rfl (fun _ => rfl) (mem_range.mp hi)]
    exact hs i
  rw [sum_congr rfl hh,scanEq (#[] : RowZ) f (Transfer.rolled A b k N d D (localSize N d) w p R C)
    rfl (fun _ => rfl) (Nat.zero_le _)]
  rw [sum_const,card_range,smul_eq_mul]
  rfl

def total (t : Layers) := capacity t.high + capacity t.mid + capacity t.low

theorem totalBound (hn : 2^32 ≤ N) (A : ℕ → Weights) (b k : ℕ) (w p : Bool) (R : ReadZ) :
    total (build A b k N w p R) ≤ 393216*N := by
  simp only [total,build,stageCapacity]
  exact localTotal hn

def Sized (h : ℕ) (x : Pile) :=
  x.length ≤ h ∧ ∀ v ∈ x, v.2.size = 94

def Bounded (h : ℕ) (t : BankZ) :=
  ∀ i j, Sized h ((t.getD i #[]).getD j [])

def ChildBound (h : ℕ) : ChildZ → Prop
  | none => True
  | some (_,T) => Bounded h T

theorem emptySized (h : ℕ) : Sized h [] := by simp [Sized]

theorem mergeSize (h : ℕ) (x y : Pile) (hy : Sized h y) : Sized h (Transfer.merge x y) := by
  induction x generalizing h y with
  | nil => simpa only [Transfer.merge] using emptySized h
  | cons a xs ih =>
    cases y with
    | nil => exact emptySized h
    | cons b ys =>
      have hl := hy.1
      simp only [List.length_cons] at hl
      have hh := ih (h-1) ys ⟨by omega,fun v hv => hy.2 v (List.mem_cons_of_mem _ hv)⟩
      rw [Transfer.merge]
      refine ⟨by rw [List.length_cons]; have := hh.1; omega,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|ht
      · simp [Transfer.plus]
      · exact hh.2 v ht

theorem rollSize {C : ChildZ} {h : ℕ} (hc : ChildBound h C)
    (A : ℕ → Weights) (b k N d D m : ℕ) (w p : Bool) (R : ReadZ)
    (i j : ℕ) (prev : RowZ) :
    Sized (h+1) ((roll A b k N d D m w p R C i prev).getD j []) := by
  have hh (t r : ℕ) : Sized h (inheritZ N t r C) := by
    cases C with
    | none => exact emptySized _
    | some a => exact (show Bounded h a.2 from hc) _ _
  have hv (t r : ℕ) (v : NodesZ) :
      Sized (h+1) (inheritZ N t r C ++ [(m,fit A b k v)]) := by
    refine ⟨by simpa using (hh t r).1,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with ha|ha
    · exact (hh t r).2 _ ha
    · simp only [List.mem_singleton] at ha
      subst x
      simp [fit]
  unfold Transfer.roll
  by_cases hj : j < 16*N.sqrt*m
  · rw [tabGet _ _ hj]
    dsimp only
    split
    · exact hv _ _ _
    · exact mergeSize _ _ _ (hv _ _ _)
  · simp [Array.getD_eq_getD_getElem?,hj,emptySized]

end Rectangles.Analysis.Digits.Fast.Level
