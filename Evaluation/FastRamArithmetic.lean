import FastRamSlots

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m b N a i j k : ℕ} {s : Bank w} {M : Mem w}

/-- A fixed pair of memory addresses. Neither the source cells nor the target
    are required to be distinct. -/
def fetchTwo (i j : ℕ) := loadAt 0 i ⋆ₘ loadAt 1 j
def operands (s : Bank w) (M : Mem w) (i j : ℕ) :=
  set (scratch (set (scratch s i) 0 (M i)) j) 1 (M j)

theorem loadAtLen (d : Reg) (i : ℕ) : (loadAt d i).len = i+3 := by
  rw [loadAt,Code.len,Code.len,Code.len,addressAtLen]

theorem storeAtLen (i : ℕ) : (storeAt i).len = i+3 := by
  rw [storeAt,Code.len,Code.len,Code.len,addressAtLen]

theorem fetchTwoSpec (hs : Registers N b s) (hb : b < w) (ht : DigitTable m b (N+2) M)
    (hi : i < m) (hj : j < m) :
    Run m (fetchTwo i j) s M (operands s M i j) M (fetchTwo i j).len ∧
      ProductState b (N+2) (M i) (M j) (s 2) (operands s M i j) := by
  refine ⟨?_,hb,rfl,rfl,rfl,hs.mask,hs.shift,hs.base⟩
  rw [fetchTwo,Code.len,loadAtLen,loadAtLen]
  exact .seq (loadAtSpec s M 0 hi ht.fits) (loadAtSpec _ M 1 hj ht.fits)

theorem Saved.changeBelow (ht : Saved m N b M) (hi : i < N) (x : Word w) :
    Saved m N b (Function.update M i x) := by
  refine ⟨⟨ht.table.fits,ht.table.room,?_⟩,?_,?_⟩
  · intro j hj k hk
    rw [Function.update_of_ne (by omega : N+2+(j*radix b+k) ≠ i),ht.table.read j hj k hk]
  · rw [Function.update_of_ne hi.ne',ht.shift]
  · rw [Function.update_of_ne (by omega : N+1 ≠ i),ht.mask]

inductive Arithmetic where
  | op (o : Op)
  | mul

def Arithmetic.emit (a : ℕ) : Arithmetic → Code
  | .op o => .cpu (.op o 2 0 1)
  | .mul => multiplyCode a

def Arithmetic.value (x y : Word w) : Arithmetic → Word w
  | .op o => alu o x y
  | .mul => x*y

theorem Arithmetic.spec {x y z : Word w} (o : Arithmetic) (ht : DigitTable m b (N+2) M)
    (hs : ProductState b (N+2) x y z s) (hk : w ≤ b*count a) :
    ∃ t, Run m (o.emit a) s M t M (o.emit a).len ∧
      ProductState b (N+2) x y (o.value x y) t := by
  cases o with
  | mul => exact multiplySpec ht hs hk
  | op o =>
    refine ⟨gate s o 2 0 1,.cpu (.op ..),hs.width,hs.first,hs.second,?_,
      hs.mask,hs.shift,hs.base⟩
    change alu o (s 0) (s 1) = alu o x y
    rw [hs.first,hs.second]

def stepAt (a i j k : ℕ) (o : Arithmetic) :=
  fetchTwo i j ⋆ₘ o.emit a ⋆ₘ storeAt k

theorem stepAtLen (a i j k : ℕ) (o : Arithmetic) :
    (stepAt a i j k o).len = i+j+k+9+(o.emit a).len := by
  rw [stepAt,fetchTwo,Code.len,Code.len,Code.len,loadAtLen,loadAtLen,storeAtLen]
  omega

theorem stepAtSpec (o : Arithmetic) (hs : Registers N b s) (ht : Saved m N b M)
    (hb : b < w) (ha : w ≤ b*count a) (hi : i < m) (hj : j < m) (hk : k < N) :
    let T := Function.update M k (o.value (M i) (M j))
    ∃ t, Run m (stepAt a i j k o) s M t T (stepAt a i j k o).len ∧
      Registers N b t ∧ Saved m N b T := by
  intro T
  have hr := ht.table.room
  obtain ⟨hl,hu⟩ := fetchTwoSpec hs hb ht.table hi hj
  obtain ⟨u,he,hv⟩ := o.spec ht.table hu ha
  have hw := storeAtSpec u M (by omega : k < m) ht.table.fits
  rw [hv.acc] at hw
  refine ⟨scratch u k,?_,⟨hv.shift,hv.mask,hv.base⟩,ht.changeBelow hk _⟩
  rw [stepAt,Code.len,Code.len,storeAtLen]
  exact .seq hl (.seq he hw)

theorem storedProduct {x y : ℤ} {R : ℕ} (hs : Registers N b s)
    (ht : Saved m N b M) (hb : b < w) (ha : w ≤ b*count a)
    (hi : i < N) (hj : j < N) (hk : k < N)
    (hx : M i = (x:Word w)) (hy : M j = (y:Word w))
    (hw : R+1 < w) (hxy : Width.Small R (x*y)) :
    ∃ t T, Run m (stepAt a i j k .mul) s M t T (i+j+k+8+ticks a) ∧
      Registers N b t ∧ Saved m N b T ∧ decode (T k) = x*y ∧
      ∀ r, r ≠ k → T r = M r := by
  have hr := ht.table.room
  obtain ⟨t,he,hu,hh⟩ := stepAtSpec .mul hs ht hb ha
    (by omega : i < m) (by omega : j < m) hk
  have hl : (stepAt a i j k .mul).len = i+j+k+8+ticks a := by
    rw [stepAtLen,Arithmetic.emit,← ticksEq]; omega
  rw [hl] at he
  refine ⟨_,_,he,hu,hh,?_,fun _ h ↦ Function.update_of_ne h _ _⟩
  rw [Function.update_self,Arithmetic.value,hx,hy,← Int.cast_mul,decoded hxy hw]

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
