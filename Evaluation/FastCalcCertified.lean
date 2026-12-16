import FastCalcAccuracy

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

variable {N s l r : α → ℕ} {W k : ℕ} {st : State W} {M : Mem W}
attribute [local irreducible] RadialNode.prepare answer matrixBits Catalogue.columns
  Catalogue.bitsQ Transfer.line

theorem transfer {n₀ : ℕ} {vs : List ℤ} (h : Batch.results M k vs)
    (ht : ∀ i < vs.length, st.mem (i+n₀) = M (k+i)) :
    Batch.results st.mem n₀ vs := by
  induction vs generalizing k n₀ with
  | nil => trivial
  | cons v vs ih =>
    have he := ht 0 (by simp)
    simp only [Nat.zero_add,Nat.add_zero] at he
    refine ⟨he.symm ▸ h.1,ih h.2 ?_⟩
    intro i hi
    have hu := ht (i+1) (by simpa using hi)
    rwa [show i+(n₀+1) = i+1+n₀ by omega,show k+1+i = k+(i+1) by omega]

theorem lengthTwenty (v : Bool → Bool → Series.Fraction) : (twenty v).length = 20 := rfl

theorem certified (d : ∀ w p, Loaded E N s l r w p) :
    ∃ fs : List (Formula ι), ∀ x, Batch.valid (E x) fs ∧
      fs.map (Formula.eval (E x)) = twenty (answer (N x) (s x) (l x) (r x)) ∧
      (2^32 ≤ N x → s x < grid (N x) → 1 ≤ l x → r x ≤ (N x).sqrt →
        ∀ w, 0 < w → ∀ (T : Mem w) k, Batch.results T k (fs.map (Formula.eval (E x))) →
          ∀ st : State w, (∀ i < 20, st.mem i = T (k+i)) →
            T06.accurate 1 (N x) (s x) (l x) (r x) st) := by
  obtain ⟨fs,hf⟩ := directOutputs d
  refine ⟨fs,fun x ↦ ⟨(hf x).1,(hf x).2,?_⟩⟩
  intro hn hs hl hr w hw T k ht st hst
  rw [(hf x).2] at ht
  apply accurate hw hn hs hl hr
  apply transfer ht
  simpa only [lengthTwenty,Nat.add_zero] using hst

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
