import FastStoreWords

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N i j k : ℕ} 

namespace Cells.World
open Line Line.Fixed RegularCount Tensor
variable {α β γ : Type} {d : Codec α} {e : Codec β} {v : α} {u : β}
variable {L R B C : ℕ}

namespace Enclosed
open Codec
variable {a : Array α}

theorem content (h : ∀ x ∈ a, Enclosed B (d.pack x)) :
    Enclosed (a.size*B) (d.contents a) := by
  have t := flat (f:=d.pack) (v:=a.toList) (B:=B) (fun x hx ↦ h x (by simpa using hx))
  rw [Array.length_toList] at t
  exact t

theorem pointer (h : ∀ x ∈ a, Enclosed B (d.pack x)) (i : ℕ) :
    d.offset a i ≤ a.size*B := by
  have t := flat (f:=d.pack) (v:=a.toList.take i) (B:=B) (fun x hx ↦
    h x (by simpa using List.mem_of_mem_take hx))
  have hl : (a.toList.take i).length ≤ a.size := by
    rw [List.length_take,Array.length_toList]
    exact min_le_right _ _
  exact t.length.trans (Nat.mul_le_mul_right _ hl)

theorem index (h : ∀ x ∈ a, Enclosed B (d.pack x)) :
    Enclosed (a.size+a.size*B) (d.offsets a) := by
  refine ⟨le_trans (le_of_eq (d.offsetsLength _)) (Nat.le_add_right _ _),?_⟩
  intro z hz
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  rw [Int.natAbs_natCast]
  exact (pointer h i).trans (Nat.le_add_left _ _)

def cost (n B : ℕ) := n+n*B+n*B+1

theorem costMono (h : i ≤ j) (g : B ≤ C) : cost i B ≤ cost j C := by
  have ht := Nat.mul_le_mul h g
  unfold cost
  omega

theorem array (h : ∀ x ∈ a, Enclosed B (d.pack x)) (hn : a.size ≤ C) :
    Enclosed (cost C B) (d.arrayWords a) := by
  apply up _ (costMono hn le_rfl)
  apply ((index h).append (content h)).cons
  rw [Int.natAbs_natCast]
  omega

theorem arrayD (deflt : α) (h : ∀ i < a.size, Enclosed B (d.pack (a.getD i deflt)))
    (hn : a.size ≤ C) : Enclosed (cost C B) (d.arrayWords a) := by
  apply array _ hn
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hx
  simpa only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi,Option.getD_some] using h i hi

theorem tab {f : Fin k → α} (h : ∀ i, Enclosed B (d.pack (f i))) (hn : k ≤ C) :
    Enclosed (cost C B) (d.arrayWords (Array.ofFn f)) := by
  apply array _ (by simpa only [Array.size_ofFn])
  intro x hx
  obtain ⟨i,rfl⟩ := Array.mem_ofFn.mp hx
  exact h i

end Enclosed
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
