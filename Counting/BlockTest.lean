import BlockScan
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
variable {m a r : ℕ}

def inTile (N s m l i : ℕ) :=
  let o := cornerPair N s m l
  let k := keyZ N s m i
  let C := tileChart N s m l l
  0 ≤ k.1-o.1 ∧ k.1-o.1 ≤ C.s.A ∧ 0 ≤ k.2-o.2 ∧ k.2-o.2 ≤ C.s.B

set_option maxHeartbeats 600000 in
theorem inTileEq (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (ht : suitable N m)
    (hf : ¬flatTile N s m l r) (hi : i ∈ Ioc l r) :
    inTile N s m l i ↔ i ∈ chartSet (tileChart N s m l r) := by
  let C := tileChart N s m l r
  let o := cornerPair N s m l
  let k := keyZ N s m i
  let p : VecZ := (k.1-o.1,k.2-o.2)
  have he : inTile N s m l i ↔ p ∈ gridBox C.s.A C.s.B := by
    simp only [inTile,gridBox,mem_product,mem_Icc,and_assoc]; rfl
  rw [he]
  constructor
  · intro hg
    have hz : (o.1+p.1,o.2+p.2) = k := by simp [p]
    have ha : abscissa C p = i := by
      have hh := (moveCorner (N:=N) (s:=s) (m:=m) (l:=l) (r:=r) p).1
      change abscissa C p = (readZ N s m (o.1+p.1,o.2+p.2)).1 at hh
      rw [hh,hz]
      exact congrArg Prod.fst (show readZ N s m k = pointZ N s m i from
        decodeEncode (basisBound hm hk _).1 _)
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hi
    refine mem_image.mpr ⟨p,(clipIff p).mpr ⟨hg,?_,?_⟩,?_⟩
    · exact lt_of_lt_of_eq (by exact_mod_cast hl : (l:ℤ) < i) ha.symm
    · exact ha.le.trans (by exact_mod_cast hr)
    · change (abscissa C p).toNat = i
      rw [ha,Int.toNat_natCast]
  · intro hu
    obtain ⟨q,hq,hqi⟩ := mem_image.mp hu
    have hclip := (clipIff q).mp hq
    have hx : abscissa C q = i := by
      change (abscissa C q).toNat = i at hqi
      have hl : (l:ℤ) < abscissa C q := hclip.2.1
      omega
    have ha : 0 < C.s.A := Nat.pos_of_ne_zero (fun h => hf (Or.inl h))
    have hb : 0 < C.s.B := Nat.pos_of_ne_zero (fun h => hf (Or.inr h))
    have hd := tileDrift hm hk ha hb q hq
    change |middle N s m * idx C q - liftAt C q| ≤ _ at hd
    change idx C q = i at hqi
    rw [hqi] at hd
    have hr : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
    have hh := ht.1.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1024) (by linarith))
    have hy : tag (middle N s m) i = liftAt C q := by
      rw [tag,round_eq,Int.floor_eq_iff]
      constructor <;> linarith [abs_le.mp hd]
    have hz : readZ N s m (o.1+q.1,o.2+q.2) = pointZ N s m i := by
      obtain ⟨h1,h2⟩ := moveCorner (N:=N) (s:=s) (m:=m) (l:=l) (r:=r) q
      exact Prod.ext (h1.symm.trans hx) (h2.symm.trans hy.symm)
    have hkey : k = (o.1+q.1,o.2+q.2) := by
      unfold k keyZ
      rw [← hz]
      exact encodeDecode (basisBound hm hk _).1 _
    have hp : p = q := by simp [p,hkey]
    rw [hp]
    exact hclip.1

def testNear (N s m l i : ℕ) :=
  if flatTile N s m l l then |middle N s m*i - tag (middle N s m) i| < (uniformPlan N m).H
  else inTile N s m l i

theorem testNew (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (ht : suitable N m)
    (hl : l ≤ a) (s r : ℕ) :
    (Ioc a r).filter (fun i => ¬testNear N s m l i) = newFar N s m l a r := by
  ext i
  rw [newFar,mem_filter,mem_sdiff]
  by_cases hi : i ∈ Ioc a r
  · have hh : i ∈ Ioc l r := mem_Ioc.mpr ⟨hl.trans_lt (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2⟩
    have he : flatTile N s m l l ↔ flatTile N s m l r := Iff.rfl
    by_cases h : flatTile N s m l r
    · simp [testNear,h,he.mpr h,memRest,hh]
    · simp only [testNear,ite_eq_right (mt he.mp h),ite_eq_right h,inTileEq hm hk ht h hh]
  · simp [hi]

end Rectangles.Analysis.Line
