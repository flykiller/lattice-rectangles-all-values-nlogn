import FastBins

noncomputable section
namespace Rectangles.Analysis.Digits.Fast
open Poles Finset Spread Line Line.Fixed
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N d : ℕ}

abbrev Bank := Array (Bins ℂ)

def bank (N : ℕ) (ord w : Bool) : Bank :=
  Array.ofFn fun d : Fin (4*N.sqrt) =>
    if d.val = 0 then ⟨0,#[],0⟩ else bins N d.val ord w

def readBank (b : Bank) (d : ℕ) : Bins ℂ := b.getD d ⟨0,#[],0⟩

theorem readBankEq (hd : d ∈ Ico 1 (4*N.sqrt)) (ord w : Bool) :
    readBank (bank N ord w) d = bins N d ord w := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hd
  simp [readBank,bank,Array.getD_eq_getD_getElem?,hu,show d ≠ 0 by omega]

def atUnit (b : Bank) (ord w : Bool) (d : ℕ) (u : U d) :=
  let v := readBank b d
  v.fixed + ∑ e ∈ divisors d, Poles.block d e
    (fun k => v.cells.getD k 0) (partner ord w) u

theorem blockOnCells (u : U d) (f g : ℕ → ℂ) (V : ℂ → ℂ)
    (h : ∀ k < d, f k = g k) :
    (∑ e ∈ divisors d, Poles.block d e f V u) = ∑ e ∈ divisors d, Poles.block d e g V u := by
  apply sum_congr rfl
  intro e he
  unfold Poles.block convolve
  apply sum_congr rfl
  intro v _
  exact congrArg (· * V (primitivePhase (v⁻¹ * restrictUnit e u)))
    (h _ (mem_Ico.mp (liftFacts he v⁻¹).1).2)

theorem atUnitEq (hd : d ∈ Ico 1 (4*N.sqrt)) (ord w : Bool) (u : U d) :
    atUnit (bank N ord w) ord w d u = convolutionValue ord N.sqrt (weights N) w d u := by
  have hb := binsSpec N (mem_Ico.mp hd).1 ord w
  simp only [atUnit,readBankEq hd,hb.2.2.1,convolutionValue]
  exact congrArg (_ + ·) (blockOnCells u _ _ (partner ord w) hb.2.2.2)

def spectrum (N : ℕ) (ord : Bool) : Source → ℂ :=
  let a := bank N ord false
  let b := bank N ord true
  fun s => pack (atUnit a ord false s.1 s.2) (atUnit b ord true s.1 s.2) *
    wave (primitivePhase s.2) (middle N)

theorem spectrumEq (ord : Bool) {s : Source} (hs : s ∈ Spread.sources N) :
    spectrum N ord s = shifted N ord s := by
  have hd : s.1 ∈ Ico 1 (4*N.sqrt) := (mem_sigma.mp hs).1
  simp only [spectrum,atUnitEq hd,shifted,coefficient,jointWeightEq]

def digitsAt (N : ℕ) (ord : Bool) : Source → VecZ :=
  let f := spectrum N ord
  fun s => encode (TwoPass.bitsIn N) (f s)

def slots (N : ℕ) :=
  ∑ ord : Bool, ∑ w : Bool, ∑ d ∈ Ico 1 (4*N.sqrt),
    (readBank (bank N ord w) d).cells.size

theorem slotsBound (N : ℕ) : slots N ≤ 64*N := by
  have hh (ord w : Bool) :
      ∑ d ∈ Ico 1 (4*N.sqrt), (readBank (bank N ord w) d).cells.size ≤ 16*N := by
    refine le_trans (b := ∑ _d ∈ Ico 1 (4*N.sqrt), 4*N.sqrt) (sum_le_sum ?_) ?_
    · intro d hd
      rw [readBankEq hd,(binsSpec N (mem_Ico.mp hd).1 ord w).1]
      exact (mem_Ico.mp hd).2.le
    · rw [sum_const,Nat.card_Ico,smul_eq_mul]
      refine (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans ?_
      exact (show 4*N.sqrt*(4*N.sqrt) = 16*(N.sqrt*N.sqrt) by ring).le.trans
        (Nat.mul_le_mul_left _ (Nat.sqrt_le N))
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => hh i j))).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_bool,smul_eq_mul]
  ring

end Rectangles.Analysis.Digits.Fast
