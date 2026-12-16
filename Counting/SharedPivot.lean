import FastChartCore
import SharedShapes
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset
open scoped Classical
variable {N s m l r : ℕ} {C : ChartZ}

def orientZ (N s : ℕ) (C : ChartZ) :=
  if ‖scaleZ N s C‖ < ‖scaleZ N s (transposeZ C)‖ then transposeZ C else C

theorem areaFlip (C : ChartZ) (i : VecZ) :
    i ∈ areaZ (transposeZ C).s ↔ i.swap ∈ areaZ C.s := by
  rw [areaZ,areaZ,regionZ,regionZ,Finset.mem_filter,Finset.mem_filter]
  simp only [transposeZ,gridBox,mem_product,projZ,Prod.fst_swap,Prod.snd_swap]
  rw [add_comm (C.s.b * i.1)]
  tauto

theorem indexFlip (C : ChartZ) (i : VecZ) : idx (transposeZ C) i = idx C i.swap := by
  simp only [idx,abscissa,projZ,transposeZ,Prod.fst_swap,Prod.snd_swap,add_comm (C.s.b*i.1)]

theorem flipSet (C : ChartZ) : chartSet (transposeZ C) = chartSet C := by
  ext j
  simp only [chartSet,mem_image,areaFlip,indexFlip]
  exact ⟨fun ⟨i,h,e⟩ => ⟨i.swap,h,e⟩,fun ⟨i,h,e⟩ => ⟨i.swap,h,e⟩⟩

theorem flipFits (hc : Fits N s C) (hn : scaleZ N s (transposeZ C) ≠ 0) :
    Fits N s (transposeZ C) := by
  refine ⟨hc.posB,hc.posA,?_,hn,?_,?_⟩
  · exact (mul_comm _ _).le.trans hc.size
  · intro i hi j hj h
    rw [indexFlip,indexFlip] at h
    exact Prod.swap_injective (hc.distinct ((areaFlip C i).mp hi) ((areaFlip C j).mp hj) h)
  · intro i hi
    have ht := hc.inside _ ((areaFlip C i).mp hi)
    have h1 : abscissa (transposeZ C) i = abscissa C i.swap := by
      simp only [abscissa,projZ,transposeZ,Prod.fst_swap,Prod.snd_swap,add_comm (C.s.b*i.1)]
    have h2 : liftAt (transposeZ C) i = liftAt C i.swap := by
      simp only [liftAt,projZ,transposeZ,Prod.fst_swap,Prod.snd_swap,add_comm (C.k*i.1)]
    rw [h1,h2,indexFlip]
    exact ht

theorem orientFits (hc : Fits N s C) : Fits N s (orientZ N s C) := by
  unfold orientZ
  split
  · rename_i h
    exact flipFits hc (norm_pos_iff.mp ((norm_nonneg _).trans_lt h))
  · exact hc

theorem orientSet (N s : ℕ) (C : ChartZ) : chartSet (orientZ N s C) = chartSet C := by
  unfold orientZ
  split
  · exact flipSet _
  · rfl

theorem dominant (N s : ℕ) (C : ChartZ) :
    ‖scaleZ N s (transposeZ (orientZ N s C))‖ ≤ ‖scaleZ N s (orientZ N s C)‖ := by
  unfold orientZ
  split
  · rename_i h; exact h.le
  · rename_i h; exact not_lt.mp h

theorem orientShape (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (he : enabled N s m l r) :
    let S := (orientZ N s (tileChart N s m l r)).s
    ∃ z ∈ shapeCodes N, S.A = 2^z.1 ∧ S.B = 2^z.2 := by
  obtain ⟨z,hz,h1,h2⟩ := shapeMem hm hk he
  unfold orientZ
  split
  · refine ⟨z.swap,?_,h2,h1⟩
    obtain ⟨hp,hq⟩ := mem_filter.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,?_⟩
    rw [gridCard] at hq
    rw [gridCard,mul_comm]
    exact hq
  · exact ⟨z,hz,h1,h2⟩

end Rectangles.Analysis.Line
