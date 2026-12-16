import FastIndexMachine

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c R i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells
open Line
variable {x y : ℤ}

structure Size (N w a c : ℕ) : Prop where
  large : 2^32 ≤ N
  positive : 0 < c
  factor : divideWidth c ≤ a
  width : w = a * precision N

theorem Size.digits (h : Size N w a c) :
    digitBits N < w ∧ w ≤ digitBits N * count a := by
  have ha := (widthFacts h.positive h.factor).1
  obtain ⟨_,hb,_,hc,_⟩ := sizes h.large (by omega : 0 < a)
  rw [h.width]
  exact ⟨hb,hc⟩

theorem Size.room (h : Size N w a c) (hr : R < c * precision N) : R+2 < w := by
  have hp := (RegularCount.largeGrid h.large).room
  have hw := divisorRoom h.positive h.factor h.width
  have ht := h.large
  have he : 32 < precision N := by
    by_contra! h'
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h'
    omega
  unfold digitBits at hw
  omega

structure Ready (m N : ℕ) (s : Bank w) (M : Mem w) : Prop where
  regs : Registers N (digitBits N) s
  tables : ArithmeticTables m N (digitBits N) M

theorem Ready.space (h : Ready m N s M) : N < m :=
  lt_of_lt_of_le (by omega) h.tables.products.table.room

/-- After a single operation only k and the nine division scratch cells
    may differ from their earlier contents. -/
def Writes (m N : ℕ) (s : Bank w) (M : Mem w) (u : Code) (cost k : ℕ) (x : ℤ) :=
  ∃ t T b, Run m u s M t T b ∧ b ≤ cost ∧ Ready m N t T ∧ T k = (x:Word w) ∧
    ∀ i ≥ 9, i ≠ k → T i = M i

theorem finishWrite {u : Code} {t : Bank w} {T : Mem w} {b cost : ℕ}
    (h : Run m u s M t T b) (hb : b + (k+3) ≤ cost) (ht : Ready m N t T) (hk : k < N)
    (hx : t 2 = (x:Word w)) (hf : ∀ i ≥ 9, T i = M i) :
    Writes m N s M (u ⋆ₘ storeAt k) cost k x := by
  have hu := storeAtSpec t T (hk.trans ht.space) ht.tables.room.fits
  refine ⟨_,_,_,h.seq hu,hb,⟨⟨ht.regs.shift,ht.regs.mask,ht.regs.base⟩,ht.tables.below hk _⟩,
    ?_,?_⟩
  · rw [Function.update_self,hx]
  · intro j hj hne
    rw [Function.update_of_ne hne,hf j hj]

def divArgs (i j : ℕ) := Code.cpu locateHeader ⋆ₘ loadAt 1 i ⋆ₘ loadAt 2 j

theorem divArgsSpec (h : Ready m N s M) (hi : i < N) (hj : j < N) :
    ∃ t, Run m (divArgs i j) s M t M (3+((i+3)+(j+3))) ∧
      (t 0).val = N ∧ t 1 = M i ∧ t 2 = M j := by
  obtain ⟨hl,he,_⟩ := locateHeaderSpec h.regs (M 0)
  have hp := h.tables.room.fits
  have hu := loadAtSpec (locations s) M 1 (hi.trans h.space) hp
  have hv := loadAtSpec (set (scratch (locations s) i) 1 (M i)) M 2 (hj.trans h.space) hp
  exact ⟨_,Run.seq (.cpu hl) (hu.seq hv),he,rfl,rfl⟩

def divideAt (a c i j k : ℕ) := (divArgs i j ⋆ₘ floorCall a c) ⋆ₘ storeAt k

theorem divideAtSpec (g : Size N w a c) (h : Ready m N s M)
    (hi : i < N) (hj : j < N) (hk : k < N)
    (h1 : M i = (x:Word w)) (h2 : M j = (y:Word w))
    (hx : Width.Small R x) (hy : Width.Small R y) (hp : 0 < y)
    (hr : R < c*precision N) :
    Writes m N s M (divideAt a c i j k) (i+j+k+12+floorTicks a c) k (x/y) := by
  obtain ⟨t,hu,hN,hi',hj'⟩ := divArgsSpec h hi hj
  obtain ⟨r,T,b,hv,hb,hrg,ht,hy',hf⟩ :=
    runFloor g.large g.positive g.factor g.width h.tables hN (hi'.trans h1) (hj'.trans h2)
      hx hy hp hr
  exact finishWrite (hu.seq hv) (by omega) ⟨hrg,ht⟩ hk hy' hf

end Cells

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
