import FastCalcFieldCaps
import FastScriptPlace
import FastCellStable

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

variable {N s : α → ℕ} {u : α → Level.RowTables} {v : α → Level.PreparedZ}
variable {k q : ℕ} {h : Fin k → Fin Nodal.orders}

/-- For each fixed layout there is a single fragment and fixed size
    thresholds. Address 14 contains the precision and 15 its dyadic unit. -/
def ComputesExtra (E : α → ι → ℤ) (n : α → ℕ) :=
  ∀ (D : ℕ) (addr : ι → ℕ) (i : ℕ), 16 ≤ i →
    ∃ (code : Fragment) (B C : ℕ),
      ∀ a c m N w, B ≤ N → C ≤ c → Size N w a c →
      ∀ (s : Bank w) (M : Mem w), Ready m N s M → ∀ x, Cells.Inputs addr (E x) i M →
        (∀ l, Width.Small (D*precision N) (E x l)) →
          code.Works a c m N s M (fun T ↦ (T 14).val = extra (n x) ∧
            (T 15).val = 2^extra (n x) ∧ ∀ j, 16 ≤ j → j < i → T j = M j)

theorem Num.computeExtra (d : Num E n) : ComputesExtra E n := by
  obtain ⟨f,hf⟩ := d.val
  intro D addr i hi
  let code := (Batch.fragment addr i [f]).seq ((moveWord i 9).seq Extra.run)
  refine ⟨code,i+Batch.depth [f]+1,f.scale D + 3,?_⟩
  intro a c m N w hN hc g s M h x haddr hb
  obtain ⟨hv,he⟩ := hf x
  have hr := formulaRoom g f hv hb he hc
  apply (Batch.place [f] g h haddr ⟨hv,True.intro⟩ hb (by omega) (by omega)
    (by simpa only [Batch.scale,max_zero] using hc)).seq
  rintro t T ht ⟨⟨h₁,_⟩,h₂⟩
  have hi' : (T i).val = n x := uintOfDecoded g.positiveWidth (h₁.trans he)
  apply (moveWordSpec (i := i) (j := 9) g ht (by omega) (by omega)).seq
  rintro r R hR ⟨h₃,h₄⟩
  apply (Extra.works g hR (show (R 9).val = n x by rw [h₃,hi']) hr).weaken
  rintro U ⟨h₅,h₆,h₇⟩
  refine ⟨h₅,h₆,fun j hj hji ↦ ?_⟩
  rw [h₇ _ hj,h₄ _ (by omega),h₂.before (by omega) hji]

theorem precisions (g : Grid E N s) (r : RowCaps E h u) (p : PlanCaps E v) (a : Num E m)
    (q : ℕ) (w : Bool) :
    ComputesExtra E (fun x ↦ Online.rotateCap k h (N x) (u x)) ∧
    ComputesExtra E (fun x ↦ Online.regularCap k (N x) (m x) (u x)) ∧
    ComputesExtra E (fun x ↦
      let f := Online.endpointCap k q (N x) (m x) (v x) w
      f+f) := by
  have d := p.endpoint g a k q w
  exact ⟨(r.rotate g).computeExtra,(r.regular g a).computeExtra,(d.add d).computeExtra⟩

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
