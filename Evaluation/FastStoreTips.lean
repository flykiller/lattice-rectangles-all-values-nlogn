import FastStorePath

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

namespace BSize
open Codec Cells.Calc
open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  nodeSamples turnBound regBoundAt fldBoundAt queryRows queryTree Interp.roots rotationDigits
  regDigitsAt fieldDigitsAt
open Nodal

theorem flagWord (b : Bool) : Enclosed 1 (Codec.flag.pack b) := by
  cases b <;> exact Enclosed.single (by decide) le_rfl

def tipsCost (B : ℕ) := 1+(1+((B+1)+((B+1)+(B+1)+1)+1)+1)+1

theorem tipWords (t : Tips)
    (h : let v := (Codec.tags t).2.2
         v.1 ≤ B ∧ v.2.1 ≤ B ∧ v.2.2 ≤ B) :
    Enclosed (tipsCost B) (Codec.tips.pack t) :=
  (flagWord (Codec.tags t).1).joined ((flagWord (Codec.tags t).2.1).joined
    ((scalarNat h.1).joined ((scalarNat h.2.1).joined (scalarNat h.2.2))))

theorem tipWindow {g : ℕ → ℕ} (h : ∀ i < k, g i ≤ B) :
    Enclosed (tipsCost B) (Codec.tips.pack (Nodal.window 0 k g)) := by
  apply tipWords
  unfold Nodal.window
  split_ifs
  · exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  · exact ⟨h 0 (by omega),Nat.zero_le _,Nat.zero_le _⟩
  · exact ⟨h 0 (by omega),h 1 (by omega),h (k-1) (by omega)⟩

theorem tipPath (N s m l r : ℕ) (p : Nodal.Path) (hx : p.x.natAbs ≤ B)
    (hd : p.dx.natAbs ≤ B) (hl : p.last ≤ B) :
    Enclosed (tipsCost (B+B*B)) (Codec.tips.pack (pathTips p (Strip.clipped N s m l r p))) := by
  unfold pathTips
  dsimp only
  split
  · exact tipWords _ ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  split
  · exact tipWords _ ⟨show p.x.toNat ≤ B+B*B by omega,Nat.zero_le _,Nat.zero_le _⟩
  apply tipWindow
  intro i hi
  exact coordBound hx hd hl (walkInside rfl hi)

theorem tips (N s m l r : ℕ) {c : ChartZ} (h : Online.chartSize c ≤ B) :
    Enclosed (tipsCost (B+B*B)) (Codec.tips.pack (Strip.tips N s m l r c)) := by
  unfold Strip.tips
  apply tipPath
  all_goals
    unfold Online.chartSize at h
    unfold Nodal.along
    split <;> simp only <;> omega

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
