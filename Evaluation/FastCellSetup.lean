import FastCellSet
import FastDivisionService

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N a c : ℕ} 

namespace Cells.IndexSet

/-- Preprocessing is paid once. Initializing query arguments anywhere in
    the first N words leaves the tables available to each index program. -/
theorem setup (hn : 2^32 ≤ N) (ha : 2 ≤ a) (he : w = a * precision N) :
    Fits prepareArithmetic.program N w (divisionSpace N) ∧ divisionSpace N+9 = 3*N+11 ∧
    ∃ (st : State w) (j cost : ℕ),
      Runs prepareArithmetic.program (divisionSpace N) (init w N) st j cost ∧
      j ≤ 5*precision N+60*N+37 ∧ cost ≤ 6*w*j ∧ (st.reg 0).val = N ∧
      (∀ i < N, st.mem i = wrap w 0) ∧ Ready (divisionSpace N) N st.reg st.mem ∧
      ∀ T : Mem w, (∀ i ≥ N, T i = st.mem i) → Ready (divisionSpace N) N st.reg T := by
  obtain ⟨hf,hr,st,j,b,hj,hk,hb,hs,hg,ht,hu,hz⟩ := prepareArithmeticRuns hn ha he
  have hh : ArithmeticTables (divisionSpace N) N (digitBits N) st.mem :=
    ⟨ht,hu,auxRoomOf hn ha he⟩
  exact ⟨hf,hr,st,j,b,hj,hk,hb,hs,hz,⟨hg,hh⟩,fun _ h ↦ ⟨hg,hh.above h⟩⟩

theorem service (hc : minimum ≤ c) :
    ∃ B, ∀ a ≥ B, ∀ N, 2^32 ≤ N →
      let w := a*precision N
      let m := divisionSpace N
      Limits c ∧ Size N w a c ∧ 7 ≤ a ∧
      Fits prepareArithmetic.program N w m ∧ m+9 = 3*N+11 ∧
      ∃ (st : State w) (j b : ℕ),
        Runs prepareArithmetic.program m (init w N) st j b ∧
        j ≤ 5*precision N+60*N+37 ∧ b ≤ 6*w*j ∧ (st.reg 0).val = N ∧
        (∀ i < N, st.mem i = wrap w 0) ∧ Ready m N st.reg st.mem ∧
        ∀ T : Mem w, (∀ i ≥ N, T i = st.mem i) →
          Ready m N st.reg T ∧ ∀ u ∈ stages, ∀ P,
          u.Works a c m N st.reg T P → executes u a c m N st.reg T P := by
  obtain ⟨B,hb⟩ := common hc
  refine ⟨B,fun a ha N hn ↦ ?_⟩
  obtain ⟨hl,hr⟩ := hb a ha N hn
  obtain ⟨hf,hm,st,j,b,hj,hk,hc',hs,hz,ht,hu⟩ :=
    setup hn (le_trans (by decide : 2 ≤ 7) hr.lower) hr.size.width
  exact ⟨hl,hr.size,hr.lower,hf,hm,st,j,b,hj,hk,hc',hs,hz,ht,
    fun T h ↦ ⟨hu T h,fun _ h' _ ↦ execute hr h' (hu T h)⟩⟩

end Cells.IndexSet
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
