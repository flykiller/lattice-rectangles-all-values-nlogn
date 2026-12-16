import FastCalcRecipe

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open RegularCount
variable {N s : α → ℕ} {addr : ι → ℕ} {i D : ℕ}

def HoldsExtra (E : α → ι → ℤ) (addr : ι → ℕ) (i D : ℕ)
    (n : α → ℕ) (code : Fragment) (B C : ℕ) :=
  ∀ a c m N w, B ≤ N → C ≤ c → Size N w a c →
      ∀ (s : Bank w) (M : Mem w), Ready m N s M → ∀ x, Cells.Inputs addr (E x) i M →
        (∀ l, Width.Small (D*precision N) (E x l)) →
          code.Works a c m N s M (fun T ↦ (T 14).val = extra (n x) ∧
            (T 15).val = 2^extra (n x) ∧ ∀ j, 16 ≤ j → j < i → T j = M j)

def ListExtra (E : α → ι → ℤ) (addr : ι → ℕ) (i D : ℕ) (fs : List (α → ℕ))
    (us : List Fragment) (B C : ℕ) :=
  ∀ n ∈ fs, ∃ u ∈ us, HoldsExtra E addr i D n u B C

theorem collect (fs : List (α → ℕ)) (hf : ∀ n ∈ fs, ComputesExtra E n)
    (addr : ι → ℕ) (hi : 16 ≤ i) (D : ℕ) :
    ∃ (us : List Fragment) (B C : ℕ), us.length = fs.length ∧ ListExtra E addr i D fs us B C := by
  induction fs with
  | nil => exact ⟨[],0,0,rfl,fun _ e ↦ by cases e⟩
  | cons n fs ih =>
    obtain ⟨u,b,c,hu⟩ := hf n List.mem_cons_self D addr i hi
    obtain ⟨us,b',c',hl,ht⟩ := ih (fun n h ↦ hf n (List.mem_cons_of_mem _ h))
    refine ⟨u::us,max b b',max c c',by simp [hl],?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl|hs
    · refine ⟨u,List.mem_cons_self,?_⟩
      intro A C M N W hN hC
      exact hu A C M N W (by omega) (by omega)
    · obtain ⟨v,hv,he⟩ := ht _ hs
      refine ⟨v,List.mem_cons_of_mem _ hv,?_⟩
      intro A C M N W hN hC
      exact he A C M N W (by omega) (by omega)

noncomputable def caps (N : α → ℕ) : List (α → ℕ) :=
  [fun x ↦ turnBound (N x),fun x ↦ regBoundAt (N x) false,fun x ↦ regBoundAt (N x) true,
    fun x ↦ fldBoundAt (N x) false false,fun x ↦ fldBoundAt (N x) false true,
    fun x ↦ fldBoundAt (N x) true false,fun x ↦ fldBoundAt (N x) true true,
    fun x ↦ sizeAt (N x)+sizeAt (N x)+1,fun x ↦ sizeAt (N x)+1+1]

theorem capList (t : ∀ w p, Measured E N s w p) (addr : ι → ℕ) (hi : 16 ≤ i) (D : ℕ) :
    ∃ (us : List Fragment) (B C : ℕ), us.length = 9 ∧
      ListExtra E addr i D (caps N) us B C := by
  obtain ⟨a,b,c,f,g⟩ := adjustments t
  apply collect (caps N) _ addr hi D
  intro n hn
  simp only [caps,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b false
  · exact b true
  · exact c false false
  · exact c false true
  · exact c true false
  · exact c true true
  · exact f
  · exact g

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
