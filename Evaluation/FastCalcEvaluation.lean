import FastCalcRecipe
import FastScriptCommit

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

variable {N s l r : α → ℕ} {a c D W i m : ℕ} {addr : ι → ℕ}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  answer RadialNode.prepare Batch.fragment commit

def written (N s l r : ℕ) (M : Mem W) : Prop :=
  Batch.results M 0 (twenty (answer N s l r))

def finish (addr : ι → ℕ) (i : ℕ) (fs : List (Formula ι)) :=
  (Batch.fragment addr i fs).seq (commit i)

theorem write {x₀ : α} (g : Size (N x₀) W a c) {t : Bank W} {M : Mem W}
    (h : Ready m (N x₀) t M) (hi : 20 ≤ i) (j : Cells.Inputs addr (E x₀) i M)
    (hb : ∀ k, Width.Small (D*precision (N x₀)) (E x₀ k))
    {fs : List (Formula ι)} (hv : Batch.valid (E x₀) fs)
    (he : fs.map (Formula.eval (E x₀)) = twenty (answer (N x₀) (s x₀) (l x₀) (r x₀)))
    (hn : i+Batch.depth fs+20 ≤ N x₀) (hc : Batch.scale D fs+3 ≤ c) :
    (finish addr i fs).Works a c m (N x₀) t M (fun T ↦
      written (N x₀) (s x₀) (l x₀) (r x₀) T ∧ ∀ z ≥ 20, z < i ∨ i+Batch.depth fs ≤ z →
        T z = M z) := by
  apply (Batch.place fs g h j hv hb (by omega) (by omega) hc).seq
  rintro t' M' h' ⟨hv',hs⟩
  rw [he] at hv'
  apply (commitSpec g h' (by omega) hi).weaken
  rintro T ⟨ht,hk⟩
  constructor
  · have hh := transfer (st := (⟨0,t',T⟩ : State W)) (n₀ := 0) hv' (by
      simp only [lengthTwenty,Nat.add_zero]
      exact ht)
    exact hh
  · intro z hz hq
    rw [hk _ hz,hs z (by omega) hq]

theorem written.accurate {N s l r : ℕ} {st : State W} (h : written N s l r st.mem)
    (hw : 0 < W) (hn : 2^32 ≤ N) (hs : s < grid N) (hl : 1 ≤ l) (hr : r ≤ N.sqrt) :
    T06.accurate 1 N s l r st := Calc.accurate hw hn hs hl hr h

def Evaluation (E : α → ι → ℤ) (N s l r : α → ℕ) (addr : ι → ℕ) (i D : ℕ)
    (u : Fragment) (B C : ℕ) :=
  ∀ a c m W x, B ≤ N x → C ≤ c → Size (N x) W a c →
    ∀ (t : Bank W) (M : Mem W), Ready m (N x) t M → Cells.Inputs addr (E x) i M →
      (∀ j, Width.Small (D*precision (N x)) (E x j)) →
      u.Works a c m (N x) t M (fun T ↦ written (N x) (s x) (l x) (r x) T ∧
        ∀ j ≥ 20, j < i ∨ B ≤ j → T j = M j)

theorem Sources.evaluation (d : Sources E N s l r) (addr : ι → ℕ) (hi : 20 ≤ i) (D : ℕ) :
    ∃ (u : Fragment) (B C : ℕ), Evaluation E N s l r addr i D u B C := by
  obtain ⟨fs,hf⟩ := d.formulas
  refine ⟨finish addr i fs,i+Batch.depth fs+20,Batch.scale D fs+3,?_⟩
  intro a c m W x hn hc g t M ht haddr hb
  apply (write (N := N) (s := s) (l := l) (r := r) g ht hi haddr hb
    (hf x).1 (hf x).2 hn hc).weaken
  rintro T ⟨h,h'⟩
  exact ⟨h,fun j hj hq ↦ h' j hj (by omega)⟩

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
