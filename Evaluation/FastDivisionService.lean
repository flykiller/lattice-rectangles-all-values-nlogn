import FastDivisionCall

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N a c : ℕ} 

/-- The caller can change all cells below N between invocations. The program
    reads N and its two operands from the first three registers. -/
theorem divisionService (hn : 2^32 ≤ N) (hc : 0 < c) (ha : divideWidth c ≤ a)
    (he : w = a*precision N) :
    Fits prepareArithmetic.program N w (divisionSpace N) ∧
    Fits (divisionCall a c).program N w (divisionSpace N) ∧
    divisionSpace N+9 = 3*N+11 ∧
    ∃ (st : State w) (j cost : ℕ),
      Runs prepareArithmetic.program (divisionSpace N) (init w N) st j cost ∧
      j ≤ 5*precision N+60*N+37 ∧ cost ≤ 6*w*j ∧
      ArithmeticTables (divisionSpace N) N (digitBits N) st.mem ∧
      (∀ i < N, st.mem i = wrap w 0) ∧
      ∀ T : Mem w, ArithmeticTables (divisionSpace N) N (digitBits N) T →
        Divides (divisionSpace N) N a c T := by
  obtain ⟨hf,hr,st,j,k,hj,hk,hc',hz,ht,_⟩ := seedService hn (widthFacts hc ha).1 he
  exact ⟨hf,divisionCallFits hn hc ha he ht,hr,st,j,k,hj,hk,hc',ht,hz,
    fun _ hu ↦ unsignedCallRuns hn hc ha he hu⟩

theorem fixedDivision (c : ℕ) (hc : 0 < c) :
    ∃ a K, 0 < a ∧ 0 < K ∧ K = callTicks a c ∧
      ∀ N, 2^32 ≤ N →
      let w := a*precision N
      let m := divisionSpace N
      Fits prepareArithmetic.program N w m ∧ Fits (divisionCall a c).program N w m ∧
      m+9 = 3*N+11 ∧
      ∃ (st : State w) (j cost : ℕ),
        Runs prepareArithmetic.program m (init w N) st j cost ∧
        j ≤ 5*precision N+60*N+37 ∧ cost ≤ 6*w*j ∧
        ArithmeticTables m N (digitBits N) st.mem ∧ (∀ i < N, st.mem i = wrap w 0) ∧
        ∀ T : Mem w, ArithmeticTables m N (digitBits N) T → Divides m N a c T := by
  have ha := (widthFacts hc (le_refl (divideWidth c))).1
  exact ⟨divideWidth c,callTicks (divideWidth c) c,by omega,by unfold callTicks; omega,rfl,
    fun _ hn ↦ divisionService hn hc le_rfl rfl⟩


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
