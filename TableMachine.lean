import PaperSolution
import TableProgram

/- Relate the source evaluator to both compiled branches and to the final
   memory of one program. All four bounds use the very same run and state. -/
namespace Rectangles.TableProgram
open Analysis Paper
open Analysis.Digits.Fast.CyclicRow.Ram.Flow.Cells.Setup

theorem emitConstant (L i : ℕ) :
    Whole.Short.cell L i = ((FiniteTable.compute L).getD i 0).toNat := by
  rw [finite]
  rfl

theorem small {L N i : ℕ} (h : N < L) (hi : i < N) :
    (Whole.Short.cell L i : ℤ) = (run N).getD i 0 := by
  rw [emitConstant, ← take h.le hi, literal (hi.trans h), Int.toNat_natCast]

theorem large (p : Whole.Unified.Plan) {N : ℕ} (h : p.cutoff ≤ N) :
    Reap.Answers.array N = run N := by
  rw [same]
  exact Reap.Answers.eq (p.big.threshold.trans h)

def Compiled (p : Whole.Unified.Plan) : Prop :=
  (∀ i, Whole.Short.cell p.cutoff i =
    ((FiniteTable.compute p.cutoff).getD i 0).toNat) ∧
  ∀ N, (N < p.cutoff → ∀ i < N,
    (Whole.Short.cell p.cutoff i : ℤ) = (run N).getD i 0) ∧
    (p.cutoff ≤ N → Reap.Answers.array N = run N)

def Implements (p : Whole.Unified.Plan) : Prop :=
  0 < p.scale ∧ Compiled p ∧ ∀ N,
    Fits p.program N (p.words N) (p.memory N) ∧ (run N).size = N ∧
    ∃ (st : State (p.words N)) (j b : ℕ),
      Runs p.program (p.memory N) (init (p.words N) N) st j b ∧
      Exact N st ∧ (∀ i < N, ((st.mem i).val : ℤ) = (run N).getD i 0) ∧
      j ≤ p.total*(N+1)*precision N ∧ p.memory N+9 ≤ p.total*(N+1) ∧
      b ≤ p.total*(N+1)*precision N^2 ∧ (p.memory N+9)*p.words N ≤ p.total*(N+1)*precision N

theorem implements (p : Whole.Unified.Plan) : Implements p := by
  refine ⟨p.room.positive, ⟨emitConstant _, fun _ => ⟨fun h _ hi => small h hi, large p⟩⟩,
    fun N => ?_⟩
  obtain ⟨hf,st,j,b,hr,he,hj,hm,hb,hs⟩ := p.charged N
  refine ⟨hf,(correct N).1,st,j,b,hr,he,?_,hj,hm,hb,hs⟩
  intro i hi
  rw [he i hi, (correct N).2 i hi]

theorem certified : ∃ p, Implements p := by
  obtain ⟨p⟩ := Whole.Unified.existsPlan
  exact ⟨p,implements p⟩

end Rectangles.TableProgram
