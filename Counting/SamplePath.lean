import FastIndexPath
import SampleRanks
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s m l r i : ℕ} {u : ℝ} {C : ChartZ}

theorem alongEq (hf : C.s.A = 0 ∨ C.s.B = 0)
    {p : VecZ} (h : p ∈ gridBox C.s.A C.s.B) :
    ∃ k : ℤ, (0 ≤ k ∧ k ≤ (along C).last) ∧ coord (along C) k = abscissa C p ∧
      heightAt (along C) k = liftAt C p := by
  simp only [gridBox,mem_product,mem_Icc] at h
  unfold along
  split
  · have hx : p.1 = 0 := by omega
    exact ⟨p.2,h.2,by simp [coord,abscissa,projZ,hx],by simp [heightAt,liftAt,projZ,hx]⟩
  · have hx : p.2 = 0 := by omega
    exact ⟨p.1,h.1,by simp [coord,abscissa,projZ,hx],by simp [heightAt,liftAt,projZ,hx]⟩

theorem projected (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hlen : r-l ≤ 2*rad N*m)
    (hi : i ∈ rest N s m l r) :
    let C := tileChart N s m l r
    ∃ p ∈ gridBox C.s.A C.s.B, abscissa C p = i ∧ liftAt C p = tag (middle N s m) i := by
  intro C
  let o := cornerPair N s m l
  let k := keyZ N s m i
  let p : VecZ := (k.1-o.1,k.2-o.2)
  have he : (o.1+p.1,o.2+p.2) = k := by simp [p]
  have ht := mem_product.mp (groupContains hm hlen hi)
  have hg : p ∈ gridBox C.s.A C.s.B := mem_product.mpr ⟨moveAxis ht.1,moveAxis ht.2⟩
  have hh := moveCorner (N:=N) (s:=s) (m:=m) (l:=l) (r:=r) p
  change abscissa C p = (readZ N s m (o.1+p.1,o.2+p.2)).1 ∧
    liftAt C p = (readZ N s m (o.1+p.1,o.2+p.2)).2 at hh
  rw [he,show readZ N s m k = pointZ N s m i from decodeEncode (basisBound hm hk _).1 _] at hh
  exact ⟨_,hg,hh⟩

def rowTips (N s m l r : ℕ) :=
  let p := along (tileChart N s m l r)
  pathTips p (bounds p l r (middle N s m) (uniformPlan N m).H)

theorem rowSpec (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hlen : r-l ≤ 2*rad N*m)
    (hf : flatTile N s m l r) : captures (rest N s m l r) 0 (rowTips N s m l r) := by
  let p := along (tileChart N s m l r)
  apply pathSpec
  · intro j
    simp only [boundsEq]
    constructor
    · intro hj
      obtain ⟨q,hq,hx,hy⟩ := projected hm hk hlen hj
      obtain ⟨k,hk,h1,h2⟩ := alongEq (C:=tileChart N s m l r) hf hq
      obtain ⟨hl,hr⟩ := mem_Ioc.mp (memRest.mp hj).1
      refine ⟨k,?_⟩
      rw [h1,h2,hx,hy,Int.toNat_natCast,Int.cast_natCast]
      exact ⟨⟨hk,by omega,by omega,(memRest.mp hj).2⟩,rfl⟩
    · rintro ⟨k,⟨_,hl,hr,ht⟩,rfl⟩
      apply memRest.mpr
      refine ⟨mem_Ioc.mpr (by omega),?_⟩
      unfold tag
      refine lt_of_le_of_lt (round_le _ (heightAt p k)) ?_
      rw [← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg (by omega)]
      exact ht
  · intro k h
    have := ((boundsEq _ _ _ _ _ _).mp h).2.1
    omega

def rowLookup (N s m l r : ℕ) (u : ℝ) (w p : Bool) :=
  readTips (targetRow N u w p) (arrayRow N u w p) (middle N s m) (rowTips N s m l r)

theorem rowLookupEq (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hlen : r-l ≤ 2*rad N*m)
    (hf : flatTile N s m l r) (u : ℝ) (w p : Bool) :
    rowLookup N s m l r u w p = flatRead N s m l r u w p := by
  rw [rowLookup,readTipsEq (rowSpec hm hk hlen hf)]
  rfl

def boxLookup (N : ℕ) (u : ℝ) (C : ChartZ) (w p : Bool) :=
  match frameAt N (addressZ C) (digitsZ N u C) with
  | none => 0
  | some F =>
    linearRead C.s F axesZ (weightZ N C p) w (growthR N)
      (diffZ N (offZ N u C)) (diffZ N (slZ N u C)) (scaleZ N u C) +
    readTips (targetRow N u w p) (arrayRow N u w p) (angle N u) (rankTips C F)

theorem boxLookupEq (hc : Fits N u C) (w p : Bool) :
    boxLookup N u C w p = catalogueRead N u C w p := by
  unfold boxLookup catalogueRead
  cases frameAt N (addressZ C) (digitsZ N u C) with
  | none => rfl
  | some F =>
    dsimp only
    rw [rankTipsEq,readTipsEq (boxSpec hc F)]
    rfl
end Rectangles.Analysis.Line.Nodal
