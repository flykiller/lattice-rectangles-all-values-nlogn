import LatticeAddress
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset
open scoped Classical
variable {N s m l r e : ℕ}

def windowZ (N m : ℕ) := 2*growthR N*m
def groupTile (N s m l : ℕ) :=
  let t := middle N s m
  let b := basisZ N m t
  tileZ (factorZ m) t (windowZ N m) l b.1 b.2
def pointZ (N s m i : ℕ) : VecZ := (i,tag (middle N s m) i)
def keyZ (N s m i : ℕ) :=
  let b := basisZ N m (middle N s m)
  encodeZ b.1 b.2 (pointZ N s m i)
def readZ (N s m : ℕ) (p : VecZ) :=
  let b := basisZ N m (middle N s m)
  decodeZ b.1 b.2 p

theorem groupSize (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (s l : ℕ) :
    let T := groupTile N s m l
    (T.card:ℝ) ≤ 192*(growthR N)^2 ∨
    (∀ p ∈ T, ∀ q ∈ T, p.1 = q.1) ∨ (∀ p ∈ T, ∀ q ∈ T, p.2 = q.2) := by
  have hc : 0 < factorZ m := lt_of_lt_of_le zero_lt_one (factorPos hm)
  have hw : 0 ≤ windowZ N m := by unfold windowZ growthR; positivity
  have hh := tileFlat hc hw (basisBound hm hk (middle N s m)).2 (l:ℝ)
  rw [show 192*windowZ N m^2/factorZ m = 192*(growthR N)^2 by
    unfold windowZ factorZ; field_simp; ring] at hh
  exact hh

theorem groupContains (hm : 0 < m) (hlen : r-l ≤ 2*rad N*m)
    {i : ℕ} (hi : i ∈ rest N s m l r) :
    keyZ N s m i ∈ groupTile N s m l := by
  have hc : 0 < factorZ m := lt_of_lt_of_le zero_lt_one (factorPos hm)
  obtain ⟨hl,hh⟩ := memRest.mp hi
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hl
  apply tileContains hc
  · change |((i:ℤ):ℝ)-l| ≤ windowZ N m
    rw [Int.cast_natCast,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h1.le : (l:ℝ) ≤ i)),
      windowZ,← radEq,sub_le_iff_le_add]
    exact_mod_cast (show i ≤ 2*rad N*m+l by omega)
  · simp only [pointZ,errY,Int.cast_natCast,abs_mul,abs_of_pos hc]
    refine (mul_le_mul_of_nonneg_left hh.le hc.le).trans_eq ?_
    unfold factorZ uniformPlan windowZ
    dsimp only
    field_simp
    ring

def candidatesZ (N s m l r : ℕ) :=
  (groupTile N s m l).filter fun p =>
    let z := readZ N s m p
    (l:ℤ) < z.1 ∧ z.1 ≤ (r:ℤ) ∧ z.2 = tag (middle N s m) z.1.toNat ∧
    |middle N s m*z.1 - z.2| < (uniformPlan N m).H

theorem candidatesEq (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hlen : r-l ≤ 2*rad N*m) (s : ℕ) :
    candidatesZ N s m l r = (rest N s m l r).image (keyZ N s m) := by
  have hd := (basisBound hm hk (middle N s m)).1
  ext p
  constructor
  · intro hp
    obtain ⟨_,h1,h2,h3,h4⟩ := mem_filter.mp hp
    let z := readZ N s m p
    change (l:ℤ) < z.1 at h1
    change z.1 ≤ (r:ℤ) at h2
    change z.2 = tag (middle N s m) z.1.toNat at h3
    change |middle N s m*z.1-z.2| < _ at h4
    have hz : (z.1.toNat:ℤ) = z.1 := by omega
    refine mem_image.mpr ⟨z.1.toNat,memRest.mpr ⟨mem_Ioc.mpr (by omega),?_⟩,?_⟩
    · rw [← h3,← Int.cast_natCast (R:=ℝ) z.1.toNat,hz]
      exact h4
    · rw [keyZ,pointZ,hz,← h3]
      exact encodeDecode hd p
  · intro hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    refine mem_filter.mpr ⟨groupContains hm hlen hi,?_⟩
    have he : readZ N s m (keyZ N s m i) = pointZ N s m i := decodeEncode hd _
    obtain ⟨h1,h2⟩ := memRest.mp hi
    have := mem_Ioc.mp h1
    simp only [he,pointZ,Int.toNat_natCast,Int.cast_natCast]
    exact ⟨by omega,by omega,trivial,h2⟩

theorem prefixTile (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hlen : r-l ≤ 2*rad N*m)
    (he : e ≤ r) (s : ℕ) (f : ℕ → ℂ) :
    ∑ p ∈ (candidatesZ N s m l r).filter (fun p => (readZ N s m p).1 ≤ (e:ℤ)),
      f (readZ N s m p).1.toNat = ∑ i ∈ rest N s m l e, f i := by
  have hd := (basisBound hm hk (middle N s m)).1
  have hi (i : ℕ) : (readZ N s m (keyZ N s m i)).1 = i :=
    congrArg Prod.fst (show readZ N s m (keyZ N s m i) = pointZ N s m i from decodeEncode hd _)
  have hf : (rest N s m l r).filter (fun i => (readZ N s m (keyZ N s m i)).1 ≤ (e:ℤ)) =
      rest N s m l e := by
    ext i
    simp only [mem_filter,memRest,mem_Ioc,hi,Int.ofNat_le]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩; exact ⟨⟨ha,hd⟩,hc⟩
    · rintro ⟨⟨ha,hb⟩,hc⟩; exact ⟨⟨⟨ha,hb.trans he⟩,hc⟩,hb⟩
  rw [candidatesEq hm hk hlen,filter_image,hf,sum_image]
  · simp only [hi,Int.toNat_natCast]
  · intro i _ j _ h
    have hh := hi i
    rw [h,hi] at hh
    omega
end Rectangles.Analysis.Line
