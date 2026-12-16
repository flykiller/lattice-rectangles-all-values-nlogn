import FastPrepPowerBounds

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
namespace Frame
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


variable {A : α → Array γ} {e : Codec γ}

namespace Moments
open Level

theorem rowProgram (hr : Num W.env (fun x ↦ (W.N x).sqrt)) (hp : Num W.env p)
    (hk : ∀ x, p x ≤ k) :
    Stream W Codec.unsigned 0 (rows W p) (fun _ ↦ 1) := by
  refine ⟨((hr.add (Num.const 1)).add (Num.const 1)).eq (fun x ↦ (rowSize _ _ x).symm),
    rowWidth hk,?_,?_⟩
  · apply (Fields.single (Num.const 0).val).writer.eq
    intro x
    rw [rows,powerRow,scanZero]
    rfl
  · intro β U q i v hi hl prev
    have old : Num U.env (fun y ↦ (rows W p (q y)).getD (i y) 0) := prev
    have hv := power hi (v.number hp) (fun y ↦ hk (q y))
    apply (Fields.single (old.add hv).val).writer.eq
    intro y
    have hu := hl y
    rw [rowSize] at hu
    simp only [rows,powerRow,scanNext _ _ (Nat.le_of_lt_succ hu)]
    rfl

def width (m : ℕ) := (m+1+1)+(m+1+1)*1+1
def charge (m : ℕ) := 5*(m+1+1)+1

theorem singleLength (m j : ℕ) :
    (Codec.unsigned.arrayWords (powerRow j (m+1))).length = width m := by
  rw [FixedWidth.unsigned.length,powerRow,scanSize,width]

theorem single (hr : Num W.env (fun x ↦ (W.N x).sqrt)) (hp : Num W.env p)
    (hk : ∀ x, p x ≤ k) :
    Writer W (fun x ↦ Codec.unsigned.arrayWords (powerRow (p x) ((W.N x).sqrt+1)))
      (fun x ↦ charge (W.N x).sqrt) := by
  apply ((rowProgram hr hp hk).writer FixedWidth.unsigned).bound
  intro x _
  rw [rowSize]
  exact le_rfl

theorem size (N k : ℕ) : (Codec.pillars.pack (makePowers N k)).length =
    k+1+(k+1)*width N.sqrt+1 := by
  have he : UniformWidth (Codec.unsigned.array 0) (makePowers N k) (width N.sqrt) :=
    UniformWidth.ofFn (fun _ ↦ singleLength _ _)
  rw [show Codec.pillars.pack (makePowers N k) =
    (Codec.unsigned.array 0).arrayWords (makePowers N k) from rfl,he.length,
    makePowers,Array.size_ofFn]

theorem all (hr : Num W.env (fun x ↦ (W.N x).sqrt)) (k : ℕ) :
    Writer W (fun x ↦ Codec.pillars.pack (makePowers (W.N x) k))
      (fun x ↦ (charge (W.N x).sqrt+3)*(k+1)+1) := by
  have l := (hr.add (Num.const 1)).add (Num.const 1)
  have f : Num W.env (fun x ↦ width (W.N x).sqrt) :=
    (l.add (l.mul (Num.const 1))).add (Num.const 1)
  apply Writer.tabulate (e := Codec.unsigned.array 0)
    (f' := fun x j ↦ powerRow j.val ((W.N x).sqrt+1)) (t := fun x ↦ charge (W.N x).sqrt)
    (fun _ _ ↦ singleLength _ _) f (Num.const (k+1))
  intro β U q i v hi hl
  have h := single ((v.number hr).eq (fun y ↦ congrArg Nat.sqrt (v.size y).symm))
    hi (fun y ↦ Nat.le_of_lt_succ (hl y))
  refine (h.eq ?_).bound ?_
  · intro y
    rw [v.size]
    rfl
  · intro y _
    rw [v.size]
end Moments
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
