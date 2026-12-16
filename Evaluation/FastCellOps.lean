import FastCellDivide

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c R i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells
open Line
variable {x y : ℤ}

def roundAt (a c i j k : ℕ) := (divArgs i j ⋆ₘ nearestCall a c) ⋆ₘ storeAt k

theorem roundAtSpec (g : Size N w a c) (h : Ready m N s M)
    (hi : i < N) (hj : j < N) (hk : k < N)
    (h1 : M i = (x:Word w)) (h2 : M j = (y:Word w))
    (hx : Width.Small R x) (hy : Width.Small R y) (hp : 0 < y)
    (hr : R+2 < c*precision N) :
    Writes m N s M (roundAt a c i j k) (i+j+k+15+floorTicks a c) k (Fixed.nearest x y) := by
  obtain ⟨t,hu,hN,hi',hj'⟩ := divArgsSpec h hi hj
  obtain ⟨r,T,b,hv,hb,hrg,ht,hy',hf⟩ :=
    runNearest g.large g.positive g.factor g.width h.tables hN (hi'.trans h1) (hj'.trans h2)
      (Width.rounding hx hy hp le_rfl) hr
  exact finishWrite (hu.seq hv) (by omega) ⟨hrg,ht⟩ hk hy' hf

def testAt (i j k : ℕ) := (fetchTwo i j ⋆ₘ .cpu compareSigned) ⋆ₘ storeAt k

theorem testAtSpec (g : Size N w a c) (h : Ready m N s M)
    (hi : i < N) (hj : j < N) (hk : k < N)
    (h1 : M i = (x:Word w)) (h2 : M j = (y:Word w))
    (hx : Width.Small R x) (hy : Width.Small R y) (hr : R < c*precision N) :
    Writes m N s M (testAt i j k) (i+j+k+12) k (if x < y then 1 else 0) := by
  obtain ⟨ht,ht'⟩ := fetchTwoSpec h.regs g.digits.1 h.tables.products.table
    (hi.trans h.space) (hj.trans h.space)
  obtain ⟨hu,he,_,_,_,_,_⟩ := compareSignedSpec (M 0) (ht'.first.trans h1) (ht'.second.trans h2)
    hx hy (g.room hr)
  refine finishWrite (ht.seq (.cpu hu)) ?_
    ⟨⟨h.regs.shift,h.regs.mask,h.regs.base⟩,h.tables⟩ hk ?_ (fun _ _ ↦ rfl)
  · rw [fetchTwo,Code.len,loadAtLen,loadAtLen]
    omega
  · rw [he]
    split <;> simp

theorem arithmeticAt (o : Arithmetic) (g : Size N w a c) (h : Ready m N s M)
    (hi : i < N) (hj : j < N) (hk : k < N)
    (hv : o.value (M i) (M j) = (x:Word w)) :
    Writes m N s M (stepAt a i j k o) (stepAt a i j k o).len k x := by
  obtain ⟨t,hu,hr,_⟩ := stepAtSpec o h.regs h.tables.products g.digits.1 g.digits.2
    (hi.trans h.space) (hj.trans h.space) hk
  exact ⟨t,_,_,hu,le_rfl,⟨hr,h.tables.below hk _⟩,(Function.update_self ..).trans hv,
    fun _ _ hne ↦ Function.update_of_ne hne _ _⟩

theorem literalAt (a : ℕ) (h : Ready m N s M) (hk : k < N) (v : ℕ) :
    let u := Assignment.emit a (.literal k v)
    Writes m N s M u u.len k v := by
  obtain ⟨t,hu,hr⟩ := Assignment.literalSpec (a:=a) h.tables h.regs hk v
  refine ⟨t,_,_,hu,le_rfl,⟨hr,h.tables.below hk _⟩,?_,fun _ _ hne ↦
    Function.update_of_ne hne _ _⟩
  rw [Function.update_self,Int.cast_natCast]

end Cells

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
