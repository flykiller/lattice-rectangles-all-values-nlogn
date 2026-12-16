import FastFreeze
namespace Rectangles.Analysis.Digits.Fast.Machine
open Line Line.Fixed Poles Finset Spread Spread.TwoPass
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N : ℕ}

structure RowPlan where
  read : Source → Code

structure OrderValues where
  read : Source → VecZ

-- Return data before accepting a source. This avoids evaluating a row
-- or a complete order again when the next coordinate is requested.
@[noinline] def plan (bank : Array Op) (r : Array Row) (c : Array (Array Code)) (H d : ℕ) :
    RowPlan :=
  let row := r.getD d empty
  let fs := (factors d).map (fun e => ((bank.getD e zeroOp).run row c d H).freeze H)
  ⟨fun s => if h : s.1 = d then
    add row.head (combine fs fun f => f (h ▸ s.2)) else num 0⟩

@[noinline] def plans (bank : Array Op) (t : Memo.Bank) (N : ℕ) (ord w : Bool) : Array RowPlan :=
  let r := shelf t N ord w
  let c := coeffs N ord w
  Array.ofFn fun d : Fin (4*N.sqrt) => plan bank r c (Tensor.batchBits N) d.val

def pick (rows : Array RowPlan) (s : Source) := (rows.getD s.1 ⟨fun _ => num 0⟩).read s

@[noinline] def fastOrder (bank : Array Op) (t : Memo.Bank) (N : ℕ) (ord : Bool) : OrderValues :=
  let x := plans bank t N ord false
  let y := plans bank t N ord true
  ⟨fun s =>
    let v := (s.2 : ZMod s.1).val
    (mul (packed (pick x s) (pick y s)) (Digits.phase s.1 (v*((s.1-1)*((N+1)/2))))).eval (Memo.floorBits N)⟩

def hybridInput (N : ℕ) : Payload :=
  let t := Memo.build N
  let bank := ops N
  ⟨(fastOrder bank t N false).read,(fastOrder bank t N true).read,Cached.samples N⟩

def hybrid (N : ℕ) :=
  if 2 ≤ N then compute N (hybridInput N) else Array.replicate N (0:ℤ)

def ideal (N : ℕ) (ord w : Bool) (s : Source) :=
  schedule ((shelf (Memo.build N) N ord w).getD s.1 empty) (coeffs N ord w) s.1
    (Tensor.batchBits N) s.2

theorem plansRead (ord w : Bool) {s : Source} (hs : s ∈ Spread.sources N) :
    matchesAt (readBits N) (pick (plans (ops N) (Memo.build N) N ord w) s) (ideal N ord w s) := by
  have hd : s.1 ∈ Ico 1 (4*N.sqrt) := (mem_sigma.mp hs).1
  simp only [pick,plans,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left (mem_Ico.mp hd).2,
    Option.getD_some,plan,dite_eq_left True.intro]
  simpa only [ideal,frozenOps,Array.getD_eq_getD_getElem?] using
    frozenEq hd ((shelf (Memo.build N) N ord w).getD s.1 empty) (coeffs N ord w) s.2 (reserve hd)

theorem fastOrderGood (hn : 2 ≤ N) (ord : Bool) :
    Transfer.Accurate N ord (fastOrder (ops N) (Memo.build N) N ord).read := by
  intro s hs
  have hd : s.1 ∈ Ico 1 (4*N.sqrt) := (mem_sigma.mp hs).1
  have hp : 0 < s.1 := (mem_Ico.mp hd).1
  have he : Memo.floorBits N = bitsIn N := by
    simp only [Memo.floorBits,bitsIn,TwoPass.guard,widthEq]
  simp only [fastOrder]
  rw [packedEq (plansRead ord false hs) (plansRead ord true hs)
    (scheduleCap hd ord false (Tensor.batchBits N) s.2) (scheduleCap hd ord true (Tensor.batchBits N) s.2),he]
  rw [shifted,coefficient,jointWeightEq]
  apply Good.accurate
  apply ((scheduleGood hn hd ord false (Tensor.batchBits N) s.2).pack
    (scheduleGood hn hd ord true (Tensor.batchBits N) s.2)).product
  have hh : (primitivePhase s.2)⁻¹ = primitivePhase s.2 ^ (s.1-1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ',Nat.sub_add_cancel hp]
    exact (primitivePhaseOrder hp s.2).pow_eq_one
  rw [wave,hh,primitivePhase,← pow_mul,← pow_mul]
  exact goodPhase hp _

theorem hybridReady (hn : 2 ≤ N) : Ready N (hybridInput N) :=
  ⟨fastOrderGood hn false,fastOrderGood hn true,(ready hn).size,(ready hn).error⟩

theorem hybridCorrect (N : ℕ) :
    (hybrid N).size = N ∧
    ∀ i < N, (hybrid N).getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ) := by
  unfold hybrid
  split
  · rename_i h
    exact computed h (hybridReady h)
  · rename_i h
    simpa only [Memo.run,ite_eq_right h] using Memo.correct N

theorem hybridRefines (N : ℕ) : hybrid N = Fast.run N := by
  obtain ⟨hs,he⟩ := hybridCorrect N
  obtain ⟨hd,hf⟩ := Fast.correct N
  apply Array.ext (hs.trans hd.symm)
  intro i hi hj
  have h := (he i (hi.trans_eq hs)).trans (hf i (hj.trans_eq hd)).symm
  simpa [Array.getD_eq_getD_getElem?,hi,hj] using h

end Rectangles.Analysis.Digits.Fast.Machine
