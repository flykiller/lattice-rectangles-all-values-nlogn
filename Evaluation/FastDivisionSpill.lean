import FastRamAssignments

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m b a k d L : ℕ} {s : Bank w} {M : Mem w}

def spill (k : ℕ) : Code :=
  storeAt 2 ⋆ₘ .cpu (.op .band 2 1 1) ⋆ₘ storeAt 3 ⋆ₘ
    .cpu (addressAt k ▷ .op .shl 2 0 4) ⋆ₘ storeAt 4

def spilled (s : Bank w) (M : Mem w) (k : ℕ) :=
  Function.update (Function.update (Function.update M 2 (s 2)) 3 (s 1)) 4
    (alu .shl (s 0) (k:Word w))

theorem spillLen (k : ℕ) : (spill k).len = k+22 := by
  simp only [spill,Code.len,storeAtLen,Block.len,addressAtLen]
  omega

theorem spillSpec (ht : ArithmeticTables m N b M) (hs : Registers N b s) (hn : 8 ≤ N)
    (k : ℕ) : ∃ t, Run m (spill k) s M t (spilled s M k) (spill k).len ∧
      Registers N b t ∧ ArithmeticTables m N b (spilled s M k) := by
  have hm := ht.products.table.room
  let R := Function.update M 2 (s 2)
  let r := gate (scratch s 2) .band 2 1 1
  let T := Function.update R 3 (s 1)
  let u := gate (scratch (scratch r 3) k) .shl 2 0 4
  have h1 := storeAtSpec s M (by omega : 2 < m) ht.room.fits
  have h2 : Run m (.cpu (.op .band 2 1 1)) (scratch s 2) R r R 1 := .cpu (.op ..)
  have h3 := storeAtSpec r R (by omega : 3 < m) ht.room.fits
  rw [show r 2 = s 1 from selfAnd _] at h3
  have h4 : Run m (.cpu (addressAt k ▷ .op .shl 2 0 4)) (scratch r 3) T u T (k+2+1) :=
    .cpu (.seq (addressAtSpec _ _ _) (.op ..))
  have h5 := storeAtSpec u T (by omega : 4 < m) ht.room.fits
  have hv : ArithmeticTables m N b T :=
    (ht.below (by omega : 2 < N) _).below (by omega : 3 < N) _
  refine ⟨scratch u 4,?_,⟨hs.shift,hs.mask,hs.base⟩,hv.below (by omega : 4 < N) _⟩
  have h := h1.seq (h2.seq (h3.seq (h4.seq h5)))
  rw [spillLen,show k+22 = 2+3+(1+(3+3+(k+2+1+(4+3)))) by omega]
  exact h

/-- Slots 0 and 1 retain the dividend and divisor. Slots 2 and 3 hold the
    reciprocal pair, and slot 4 holds the final shift count. -/
structure DivisionState (x d : Word w) (p : Word w × Word w) (h : Word w)
    (M : Mem w) : Prop where
  dividend : M 0 = x
  divisor : M 1 = d
  first : M 2 = p.1
  second : M 3 = p.2
  exponent : M 4 = h

def startPair (N b d : ℕ) (M : Mem w) :=
  wordSeed (auxView N M) (d:Word w) (b:Word w) (Nat.log 2 d:Word w)

def endShift (b d k : ℕ) : Word w :=
  alu .shl (alu .add (b:Word w) (Nat.log 2 d:Word w)) (k:Word w)

def loadDivision (k : ℕ) := divisionStart 1 ⋆ₘ spill k

theorem loadDivisionLen (k : ℕ) : (loadDivision k).len = k+57 := by
  rw [loadDivision,Code.len,divisionStartLen,spillLen]
  omega

theorem loadDivisionSpec (ht : ArithmeticTables m N b M) (hs : Registers N b s) (hn : 8 ≤ N)
    (ha : w ≤ b*count a) (hm : M 1 = (d:Word w)) (hd : 0 < d) (hx : d < 2^L)
    (hw : L+b ≤ w) (k : ℕ) :
    ∃ t T j, Run m (loadDivision k) s M t T j ∧ j ≤ k+9*count a+49 ∧
      Registers N b t ∧ ArithmeticTables m N b T ∧
      DivisionState (M 0) (d:Word w) (startPair N b d M) (endShift b d k) T ∧
      ∀ i ≥ 5, T i = M i := by
  have hr := ht.products.table.room
  obtain ⟨r,j,hc,hj,hg,h0,h12⟩ :=
    divisionStartSpec ht.room ht.extra hs ha (by omega : 1 < m) hm hd hx hw
  obtain ⟨t,hu,ht',ht''⟩ := spillSpec ht hg hn k
  refine ⟨t,_,_,hc.seq hu,?_,ht',ht'',⟨rfl,hm,?_,?_,?_⟩,?_⟩
  · rw [spillLen]; omega
  · exact congrArg Prod.fst h12
  · exact congrArg Prod.snd h12
  · exact congrArg (fun z ↦ alu .shl z (k:Word w)) h0
  · intro i hi
    rw [spilled,Function.update_of_ne (by omega : i ≠ 4),Function.update_of_ne (by omega : i ≠ 3),
      Function.update_of_ne (by omega : i ≠ 2)]


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
