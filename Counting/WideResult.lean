import WideStorage
import WideEuclid

namespace Rectangles.Analysis.Spread.TwoPass
open Line
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N : ℕ}

structure Input where
  low : List Packet
  highOrder : List Packet
  samples : Array VecZ

def prepare (N : ℕ) (u : Input) : Front.Tables :=
  ⟨⟨(runColumn N u.low).data,(runColumn N u.highOrder).data,
     (fastGroups N (weightData N)).data⟩,u.samples⟩

def execute (N : ℕ) (u : Input) := Front.program N (prepare N u)

def computePacket (N : ℕ) (w : Bool) (s : Source) : Packet :=
  let v := (s.2 : ZMod s.1).val
  let H := MainFFT.bits N + (12*widthZ N+5*precision N+26)
  ⟨↑(MainFFT.len N*v),s.1,(Digits.shift N w s.1 v).eval H⟩

def computeInput (N : ℕ) (samples : Array VecZ) : Input :=
  let l := Digits.sources N
  ⟨l.map (computePacket N false),l.map (computePacket N true),samples⟩

def fromSamples (N : ℕ) (samples : Array VecZ) := execute N (computeInput N samples)

noncomputable section
theorem packetEq (N : ℕ) (w : Bool) : computePacket N w = packet N w := by
  funext s
  simp only [computePacket,MainFFT.sizeEq,widthEq,packet,bitsIn,guard,Poles.val]


def input (N : ℕ) : Input :=
  ⟨(Digits.sources N).map (packet N false),(Digits.sources N).map (packet N true),
    (Front.tables N).samples⟩

-- Three integer columns. The samples still come from the analytic construction.
def tables (N : ℕ) : Front.Tables :=
  ⟨⟨(column N false).data,(column N true).data,(makeGroups N (weightData N)).data⟩,
    (Front.tables N).samples⟩

theorem prepareEq (N : ℕ) : prepare N (input N) = tables N := by
  simp only [prepare,input,tables,runEq,(fastSpec N (weightData N)).1]

theorem tablesOK (hn : 2 ≤ N) : Front.valid (Final.capacity N) (tables N) := by
  obtain ⟨hs,_,_,_,ha,_⟩ := Front.tablesOK hn
  obtain ⟨hl,_,h1⟩ := columnSpec hn false
  obtain ⟨hh,_,h2⟩ := columnSpec hn true
  obtain ⟨hg,_,hc⟩ := groupResult hn
  exact ⟨hs,hl,hh,hg,ha,h1,h2,hc⟩

theorem allCorrect (N : ℕ) : Front.correct N (tables N) := by
  by_cases hn : 2 ≤ N
  · exact Front.agreed hn (tablesOK hn)
  · simpa only [Front.correct,Front.program,ite_eq_right hn] using Front.allCorrect N

theorem output (N : ℕ) :
    let a := (execute N (input N)).counts.data
    a.size = N ∧ ∀ i < N, a.getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ) := by
  simp only [execute,prepareEq]
  exact allCorrect N

theorem fromSamplesCorrect (N : ℕ) :
    let a := (fromSamples N (Front.tables N).samples).counts.data
    a.size = N ∧ ∀ i < N, a.getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ) := by
  simp only [fromSamples,computeInput,packetEq]
  exact output N

-- Account for the processing after the packets and samples have been generated.
def work (N : ℕ) :=
  WindowDigits.jobs N (groupBits N) + (column N false).ticks + (column N true).ticks + (fastGroups N (weightData N)).ticks + Front.jobs N (tables N)

-- Allow 16K extra slots for the two 2x2 coefficient layers, the trace and normalization.
-- Logical storage for both lists of packets (three fields each), a shared
-- list of offsets, two scans for one source and an accumulation buffer.
-- The group pass adds the K weights, 2K tail sums, 2K accumulators and
-- at most 4N direction pairs. Front.cells already counts the outputs.
def cells (N : ℕ) :=
  16*N.sqrt + 6*(Spread.sources N).card + 6*Safe.wideWidth N + MainFFT.len N + 5*N.sqrt + 4*N + Front.cells N (tables N)

theorem columnWork (hn : 2 ≤ N) (w : Bool) :
    (column N w).ticks ≤ 1952*N*(precision N+1) := by
  have hl : MainFFT.len N ≤ 16*N := (Front.sizes hn).2.1
  have hw : Safe.wideWidth N ≤ precision N+20 := Nat.add_le_add_right (widthBounds hn).2 _
  have hs := Nat.mul_le_mul (sourcesBound N) (Nat.mul_le_mul_left 6 hw)
  rw [(columnSpec hn w).2.1]
  nlinarith only [hl,hs,Nat.zero_le (N*precision N)]

theorem result (hn : 2 ≤ N) :
    Front.correct N (tables N) ∧ work N ≤ 7462*N*(precision N+1) ∧
    cells N ≤ 284*N+130 ∧ bitsIn N ≤ 32*precision N+458 := by
  have h := tablesOK hn
  refine ⟨allCorrect N,?_,?_,inputWidth hn⟩
  · unfold work
    nlinarith only [WindowDigits.jobsBound hn (weightBits N),columnWork hn false,columnWork hn true,(groupResult hn).2.1,
      (fastSpec N (weightData N)).2,
      Front.jobBound hn h,Nat.zero_le (N*precision N)]
  · have hl : MainFFT.len N ≤ 16*N := (Front.sizes hn).2.1
    have hc := Front.cellBound hn h
    have hs := sourcesBound N
    have hw := (widthBounds hn).2
    have hp := Seeds.precisionSmall hn
    have hk := Nat.sqrt_le_self N
    unfold cells Safe.wideWidth
    omega

-- Add the established catalogue/preprocessing charge on its actual domain.
-- No claim is made here about the cost of generating the source coefficients.
theorem largeResult (hn : 2^32 ≤ N) :
    Front.correct N (tables N) ∧
    work N + Final.tableCharge N ≤ (7462+Final.tabConstant)*N*(precision N+1) ∧
    cells N ≤ 284*N+130 ∧ bitsIn N ≤ 32*precision N+458 := by
  obtain ⟨h,hj,hc,hb⟩ := result (N:=N) (by omega)
  exact ⟨h,(Nat.add_le_add hj (Final.tableCostExact hn)).trans_eq (by ring),hc,hb⟩

end
end Rectangles.Analysis.Spread.TwoPass
