import BlockCost
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
variable {d m a r : ℕ}

def cluster (N s m l r : ℕ) :=
  if flatTile N s m l r then rest N s m l r else chartSet (tileChart N s m l r)

theorem clusterWithin : cluster N s m l r ⊆ Ioc l r := by
  unfold cluster
  split
  · exact sdiff_subset
  · exact withinTile

theorem clusterCover (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hl : r-l ≤ 2*rad N*m) (s : ℕ) :
    rest N s m l r ⊆ cluster N s m l r := by
  unfold cluster
  split
  · exact Subset.rfl
  · exact tileCovers hm hk hl s

theorem clusterGap (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (hi : i ∈ cluster N s m l r) :
    ∃ z : ℤ, |centerB N s i (uniformPlan N m).J-z| ≤ 36*(uniformPlan N m).H := by
  rw [← middleEq]
  unfold cluster at hi
  split at hi
  · have hh := (memRest.mp hi).2
    exact ⟨tag (middle N s m) i,by linarith [abs_nonneg (middle N s m*i-tag (middle N s m) i)]⟩
  · rename_i h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    have ha : 0 < (tileChart N s m l r).s.A := Nat.pos_of_ne_zero (fun he => h (Or.inl he))
    have hb : 0 < (tileChart N s m l r).s.B := Nat.pos_of_ne_zero (fun he => h (Or.inr he))
    exact ⟨_,tileDrift hm hk ha hb q hq⟩

theorem clusterNest (hn : 2 ≤ N) (hd : 0 < d) (hs : 40*d ≤ m) (hk : m ≤ 2*N.sqrt)
    (hr : r ≤ N.sqrt) (hl : r-a ≤ 2*rad N*d) (s l : ℕ) :
    cluster N s m l r ∩ Ioc a r ⊆ cluster N s d a r := by
  intro i hi
  obtain ⟨hc,hi⟩ := mem_inter.mp hi
  have hm : 0 < m := by omega
  have hu := (mem_Ioc.mp hi).2.trans hr
  obtain ⟨z,hz⟩ := clusterGap hm hk hc
  apply clusterCover hd (by omega) hl s
  rw [memRest]
  refine ⟨hi,?_⟩
  rw [tag,middleEq]
  have hp : 0 < growthR N := by unfold growthR; positivity
  have hh : 0 < (uniformPlan N d).H := by unfold uniformPlan; dsimp; positivity
  have he : 40*(uniformPlan N m).H ≤ (uniformPlan N d).H := by
    unfold uniformPlan
    dsimp only
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hu : 40*(d:ℝ) ≤ m := by exact_mod_cast hs
    linarith only [mul_le_mul_of_nonneg_left hu hp.le]
  let x := centerB N s i (uniformPlan N d).J
  let y := centerB N s i (uniformPlan N m).J
  refine lt_of_le_of_lt (round_le x z) ?_
  have h1 : |x - turns N s i| ≤ (uniformPlan N d).H/16 := driftBound hn s hu hd
  have h2 : |y - turns N s i| ≤ (uniformPlan N m).H/16 := driftBound hn s hu hm
  have h3 := abs_sub_le x (turns N s i) y
  rw [abs_sub_comm (turns N s i)] at h3
  change |y-z| ≤ _ at hz
  linarith only [h1,h2,h3,hz,abs_sub_le x y (z:ℝ),he,hh]

end Rectangles.Analysis.Line
