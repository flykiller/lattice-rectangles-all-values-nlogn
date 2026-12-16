import FastCalcLoaded

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open Series
variable {N s l r : α → ℕ} {u : α → Fraction} {z z' : α → List ℤ}

/-- The order here is also the order of the four output blocks in T06. -/
def encode (z : Fraction) : List ℤ :=
  [z.re.toNat,(-z.re).toNat,z.im.toNat,(-z.im).toNat,z.den.toNat]

def twenty (f : Bool → Bool → Fraction) :=
  encode (f false false) ++ (encode (f false true) ++
    (encode (f true false) ++ encode (f true true)))

def Outputs (E : α → ι → ℤ) (z : α → List ℤ) : Prop :=
  ∃ fs : List (Formula ι), ∀ x, Batch.valid (E x) fs ∧ fs.map (Formula.eval (E x)) = z x

theorem Outputs.nil : Outputs E (fun _ ↦ []) := ⟨[],fun _ ↦ ⟨True.intro,rfl⟩⟩

theorem Outputs.cons (a : Z E f) (b : Outputs E z) :
    Outputs E (fun x ↦ f x :: z x) := by
  obtain ⟨t,ht⟩ := a
  obtain ⟨ts,hs⟩ := b
  exact ⟨t::ts,fun x ↦ ⟨⟨(ht x).1,(hs x).1⟩,congrArg₂ List.cons (ht x).2 (hs x).2⟩⟩

theorem validAppend {v : ι → ℤ} {l r : List (Formula ι)}
    (a : Batch.valid v l) (b : Batch.valid v r) : Batch.valid v (l++r) := by
  induction l with
  | nil => exact b
  | cons _ _ ih => exact ⟨a.1,ih a.2⟩

theorem Outputs.append (a : Outputs E z) (b : Outputs E z') :
    Outputs E (fun x ↦ z x ++ z' x) := by
  obtain ⟨t,ht⟩ := a
  obtain ⟨ts,hs⟩ := b
  refine ⟨t++ts,fun x ↦ ⟨validAppend (ht x).1 (hs x).1,?_⟩⟩
  rw [List.map_append,(ht x).2,(hs x).2]

theorem F.encode (a : F E u) : Outputs E (fun x ↦ Calc.encode (u x)) := by
  apply Outputs.cons a.re.toNat.val
  apply Outputs.cons a.re.neg.toNat.val
  apply Outputs.cons a.im.toNat.val
  apply Outputs.cons a.im.neg.toNat.val
  exact Outputs.cons a.den.toNat.val Outputs.nil

theorem allModes {answer : α → Bool → Bool → Fraction}
    (d : ∀ w p, F E (fun x ↦ answer x w p)) :
    Outputs E (fun x ↦ twenty (answer x)) :=
  (d false false).encode.append ((d false true).encode.append
    ((d true false).encode.append (d true true).encode))

noncomputable def answer (N s l r : ℕ) := Direct.query (RadialNode.prepare N) s l r

theorem directOutputs (d : ∀ w p, Loaded E N s l r w p) :
    Outputs E (fun x ↦ twenty (answer (N x) (s x) (l x) (r x))) :=
  allModes (answer := fun x ↦ answer (N x) (s x) (l x) (r x)) (fun w p ↦ (d w p).direct)

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
