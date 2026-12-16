import FastTransfer

namespace Rectangles.Analysis.Digits.Fast
open Line Line.Fixed Line.ZTransform Spread Spread.TwoPass
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N : ℕ}

-- All arrays after this interface use the existing executable integer transforms.
structure Payload where
  low : Source → VecZ
  highOrder : Source → VecZ
  samples : Array VecZ

def packets (N : ℕ) (f : Source → VecZ) :=
  (Digits.sources N).map (fun s =>
    (⟨↑(MainFFT.len N*(s.2 : ZMod s.1).val),s.1,f s⟩ : Packet))

def setup (N : ℕ) (x : Payload) :=
  TwoPass.prepare N ⟨packets N x.low, packets N x.highOrder, x.samples⟩

def compute (N : ℕ) (x : Payload) :=
  (Front.program N (setup N x)).counts.data

noncomputable section
structure Ready (N : ℕ) (x : Payload) : Prop where
  low : Transfer.Accurate N false x.low
  highOrder : Transfer.Accurate N true x.highOrder
  size : x.samples.size = grid N
  error : ∀ i < grid N, ‖unpack (Safe.workBits N) (load x.samples i) - Safe.prunedData N i‖ ≤
    2*stepSize (Safe.workBits N)

variable {x : Payload}

theorem scatterEq (N : ℕ) (f : Source → VecZ) :
    runColumn N (packets N f) = Transfer.column N f := by
  rw [← Transfer.runEq]
  simp only [packets,MainFFT.sizeEq]
  rfl

theorem valid (hn : 2 ≤ N) (h : Ready N x) : Front.valid (Final.capacity N) (setup N x) := by
  obtain ⟨hl,_,h1⟩ := Transfer.columnSpec hn false h.low
  obtain ⟨hh,_,h2⟩ := Transfer.columnSpec hn true h.highOrder
  obtain ⟨hg,_,hc⟩ := groupResult hn
  simp only [setup,TwoPass.prepare,scatterEq,(fastSpec N (weightData N)).1]
  exact ⟨h.size,hl,hh,hg,h.error,h1,h2,hc⟩

theorem computed (hn : 2 ≤ N) (h : Ready N x) :
    (compute N x).size = N ∧
    ∀ i < N, (compute N x).getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ) :=
  Front.agreed hn (valid hn h)

def jobs (N : ℕ) (x : Payload) :=
  WindowDigits.jobs N (groupBits N) + (runColumn N (packets N x.low)).ticks +
    (runColumn N (packets N x.highOrder)).ticks +
    (fastGroups N (weightData N)).ticks + Front.jobs N (setup N x)

def cells (N : ℕ) (x : Payload) :=
  16*N.sqrt + 6*(Spread.sources N).card + 6*Safe.wideWidth N + MainFFT.len N +
    5*N.sqrt + 4*N + Front.cells N (setup N x)

theorem costs (hn : 2 ≤ N) (h : Ready N x) :
    jobs N x ≤ 7462*N*(precision N+1) ∧ cells N x ≤ 284*N+130 := by
  have hh := valid hn h
  constructor
  · have eq (w : Bool) (f : Source → VecZ) (hf : Transfer.Accurate N w f) :
        (runColumn N (packets N f)).ticks = (TwoPass.column N w).ticks := by
      rw [scatterEq,(Transfer.columnSpec hn w hf).2.1,(columnSpec hn w).2.1]
    rw [jobs,eq false _ h.low,eq true _ h.highOrder]
    nlinarith only [WindowDigits.jobsBound hn (weightBits N),columnWork hn false,columnWork hn true,
      (groupResult hn).2.1,(fastSpec N (weightData N)).2,Front.jobBound hn hh,Nat.zero_le (N*precision N)]
  · have hl : MainFFT.len N ≤ 16*N := (Front.sizes hn).2.1
    have hc := Front.cellBound hn hh
    have hs := sourcesBound N
    have hw := (widthBounds hn).2
    have hp := Seeds.precisionSmall hn
    have hk := Nat.sqrt_le_self N
    unfold cells Safe.wideWidth
    omega

end
end Rectangles.Analysis.Digits.Fast
