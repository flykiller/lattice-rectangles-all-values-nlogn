import FastDivisionCode

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m b a c : ℕ} {s : Bank w} {M : Mem w}

def divisionInput : Code :=
  openHeader ⋆ₘ .cpu (.op .band 2 0 0) ⋆ₘ storeAt 0 ⋆ₘ .cpu (.op .band 2 1 1) ⋆ₘ storeAt 1

theorem divisionInputLen : divisionInput.len = 16 := by decide

def withInputs (M : Mem w) (x d : Word w) : Mem w :=
  Function.update (Function.update M 0 x) 1 d

theorem divisionInputSpec (ht : ArithmeticTables m N b M) (h0 : (s 0).val = N)
    (hn : 2 ≤ N) (hb : b < w) :
    ∃ t, Run m divisionInput s M t (withInputs M (s 1) (s 2)) 16 ∧
      Registers N b t ∧ ArithmeticTables m N b (withInputs M (s 1) (s 2)) := by
  obtain ⟨r,hc,hp⟩ := openHeaderSpec ht.products h0 hb
  have hm := ht.products.table.room
  let q := gate r .band 2 0 0
  let u := gate (scratch q 0) .band 2 1 1
  let R := Function.update M 0 (s 1)
  have he : q 2 = s 1 := (selfAnd (r 0)).trans hp.first
  have hf : u 2 = s 2 := (selfAnd (r 1)).trans hp.second
  have h1 : Run m (.cpu (.op .band 2 0 0)) r M q M 1 := .cpu (.op ..)
  have h2 := storeAtSpec q M (by omega : 0 < m) ht.room.fits
  have h3 : Run m (.cpu (.op .band 2 1 1)) (scratch q 0) R u R 1 := .cpu (.op ..)
  have h4 := storeAtSpec u R (by omega : 1 < m) ht.room.fits
  rw [he] at h2
  rw [hf] at h4
  exact ⟨scratch u 1,hc.seq (h1.seq (h2.seq (h3.seq h4))),⟨hp.shift,hp.mask,hp.base⟩,
    (ht.below (by omega : 0 < N) _).below (by omega : 1 < N) _⟩

def divisionCall (a c : ℕ) := divisionInput ⋆ₘ divisionCode a (divisionRounds c)
def callTicks (a c : ℕ) := divisionTicks a (divisionRounds c)+16

theorem divisionCallFits (hn : 2^32 ≤ N) (hc : 0 < c) (ha : divideWidth c ≤ a)
    (he : w = a*precision N) (ht : ArithmeticTables m N b M) :
    Fits (divisionCall a c).program N w m := by
  obtain ⟨ha',hk,_⟩ := widthFacts hc ha
  have hr := ht.products.table.room
  have hm := ht.room.fits
  apply Code.fits (by omega) (by omega) hm
  rw [divisionCall,Code.len,divisionInputLen,add_comm]
  have := divisionFits hn ha' he hk
  omega

theorem divisorRoom (hc : 0 < c) (ha : divideWidth c ≤ a) (he : w = a*precision N) :
    c*precision N+digitBits N ≤ w := by
  have hl := Nat.mul_le_mul_right (precision N) (widthFacts hc ha).2.2
  rw [add_mul,one_mul] at hl
  unfold digitBits
  omega


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
