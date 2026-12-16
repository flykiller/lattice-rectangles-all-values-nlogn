import FastStoreTables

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
variable {p : Nodal.Path} {I : Nodal.Span} {x : ℤ}

theorem cutInside {a b : ℤ}
    (h : (Strip.cut I a b).1 ≤ x ∧ x ≤ (Strip.cut I a b).2) :
    I.1 ≤ x ∧ x ≤ I.2 := by
  unfold Strip.cut at h
  split_ifs at h <;> try simp only at h
  all_goals omega

theorem walkInside {s m l r : ℕ} (h : I = Strip.clipped N s m l r p)
    (hi : i < lengthI I) : (Nodal.walk I p.dx i).natAbs ≤ p.last := by
  have he : I.1 ≤ Nodal.walk I p.dx i ∧ Nodal.walk I p.dx i ≤ I.2 := by
    unfold Nodal.walk
    unfold lengthI at hi
    split <;> omega
  generalize Nodal.walk I p.dx i = y at he ⊢
  rw [h] at he
  unfold Strip.clipped Strip.limits at he
  have hs := cutInside (cutInside (cutInside (cutInside he)))
  simp only at hs
  omega

theorem coordBound (hx : p.x.natAbs ≤ B) (hd : p.dx.natAbs ≤ B) (hl : p.last ≤ B)
    (hi : x.natAbs ≤ p.last) : (Nodal.coord p x).toNat ≤ B+B*B := by
  have hm := Nat.mul_le_mul hd (hi.trans hl)
  have he := Int.natAbs_add_le p.x (p.dx*x)
  rw [Int.natAbs_mul] at he
  unfold Nodal.coord
  omega

end BSize
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
