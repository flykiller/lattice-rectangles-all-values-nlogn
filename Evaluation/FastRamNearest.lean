import FastRamFloor

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c R : ℕ} {s : Bank w} {M : Mem w} {x y : ℤ}

open Line

def roundInputs : Block := .op .add 1 1 1 ▷ .op .add 1 1 2 ▷ .op .add 2 2 2
def biased (s : Bank w) := gate (gate (gate s .add 1 1 1) .add 1 1 2) .add 2 2 2
def nearestCall (a c : ℕ) := Code.cpu roundInputs ⋆ₘ floorCall a c

theorem roundInputsSpec (z : Word w) (h1 : s 1 = (x:Word w)) (h2 : s 2 = (y:Word w)) :
    Does z roundInputs s (biased s) 3 ∧ biased s 0 = s 0 ∧
      biased s 1 = ((2*x+y:ℤ):Word w) ∧ biased s 2 = ((2*y:ℤ):Word w) := by
  refine ⟨.seq (.op ..) (.seq (.op ..) (.op ..)),rfl,?_,?_⟩
  · change alu .add (alu .add (s 1) (s 1)) (s 2) = _
    rw [addEq,addEq,h1,h2,two_mul,Int.cast_add,Int.cast_add]
  · change alu .add (s 2) (s 2) = _
    rw [addEq,h2,two_mul,Int.cast_add]

theorem signedProgramsFit (hn : 2^32 ≤ N) (hc : 0 < c) (ha : divideWidth c ≤ a)
    (he : w = a*precision N) (ht : ArithmeticTables m N (digitBits N) M) :
    Fits (floorCall a c).program N w m ∧ Fits (nearestCall a c).program N w m := by
  obtain ⟨ha',hk,_⟩ := widthFacts hc ha
  have hr := ht.products.table.room
  have hm := ht.room.fits
  have hl := divisionFits hn ha' he hk
  constructor
  · apply Code.fits (by omega) (by omega) hm
    rw [floorCallLen]
    omega
  · apply Code.fits (by omega) (by omega) hm
    rw [nearestCall,Code.len,Code.len,show roundInputs.len = 3 by decide,floorCallLen]
    omega

theorem runNearest (hn : 2^32 ≤ N) (hc : 0 < c) (ha : divideWidth c ≤ a)
    (he : w = a*precision N) (ht : ArithmeticTables m N (digitBits N) M)
    (h0 : (s 0).val = N) (h1 : s 1 = (x:Word w)) (h2 : s 2 = (y:Word w))
    (h : Width.RoundRaw R x y) (hr : R < c*precision N) :
    ∃ t T j, Run m (nearestCall a c) s M t T j ∧ j+1 ≤ floorTicks a c+3 ∧
      Registers N (digitBits N) t ∧ ArithmeticTables m N (digitBits N) T ∧
      t 2 = (Fixed.nearest x y:Word w) ∧ ∀ i ≥ 9, T i = M i := by
  obtain ⟨hj,hv,hx,hy⟩ := roundInputsSpec (M 0) h1 h2
  obtain ⟨t,T,j,hk,hl,hg,hu,hq,hi⟩ := runFloor hn hc ha he ht (by rw [hv,h0]) hx hy
    h.num h.den (by have := h.positive; omega) hr
  exact ⟨_,_,_,.seq (.cpu hj) hk,by omega,hg,hu,hq,hi⟩

theorem nearestRuns (hn : 2^32 ≤ N) (hc : 0 < c) (ha : divideWidth c ≤ a)
    (he : w = a*precision N) (ht : ArithmeticTables m N (digitBits N) M)
    (h0 : (s 0).val = N) (h1 : s 1 = (x:Word w)) (h2 : s 2 = (y:Word w))
    (h : Width.RoundRaw R x y) (hr : R < c*precision N) :
    ∃ (st : State w) (j cost : ℕ),
      Runs (nearestCall a c).program m (⟨0,s,M⟩ : State w) st j cost ∧ j ≤ floorTicks a c+3 ∧
      cost ≤ 6*w*j ∧ ArithmeticTables m N (digitBits N) st.mem ∧
      decode (st.reg 2) = Fixed.nearest x y ∧ ∀ i ≥ 9, st.mem i = M i := by
  obtain ⟨t,T,j,hj,hk,_,hu,hq,hi⟩ := runNearest hn hc ha he ht h0 h1 h2 h hr
  have hw := floorRoom hn hc ha he hr
  have hm := ht.products.table.room
  obtain ⟨k,hb,hs⟩ := hj.finish (by omega) (by omega)
  exact ⟨_,_,_,hb,hk,hs,hu,(congrArg decode hq).trans (decoded h.output hw),hi⟩


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
