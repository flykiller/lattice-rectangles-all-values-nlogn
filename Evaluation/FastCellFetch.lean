import FastCellCoords

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N x : ℕ} {M : Mem w}

namespace Cells.PlaneRead
open Line Line.Fixed Level
variable {C : ChartZ} {u v h : Level.Header} {z : Build.Key}

def item (M : Mem w) (T : Box.Store) (h : Level.Header) : Nodal.Address × Box.Block :=
  let p := ((T.getD h.shape.1 #[]).getD h.shape.2 ⟨#[],#[]⟩).pages
  let a := (p.getD (M 114).val #[]).getD (M 115).val #[]
  let b := (a.getD (M 116).val #[]).getD (M 117).val #[]
  let c := (b.getD (M 118).val #[]).getD (M 119).val (Box.empty,Box.empty)
  (h.address,if h.address.code.2 then c.2 else c.1)

theorem read (hw : 0 < w) (h114 : Batch.results M 114 (values N C h z)) (T : Box.Store) :
    item M T h = (Level.openBox N T C h z).data := by
  obtain ⟨h0,h1,h2,h3,h4,h5,_⟩ := h114
  rw [item,uintOfDecoded hw h0,uintOfDecoded hw h1,uintOfDecoded hw h2,
    uintOfDecoded hw h3,uintOfDecoded hw h4,uintOfDecoded hw h5]
  simp only [Level.openBox,Level.pageC,Level.two,Series.get,Level.plane,Level.fetchC,
    horizontal,vertical,fineZ,precision]

def gather (M : Mem w) (T : Box.Store) (C : ChartZ) (u v : Level.Header) : Level.Data :=
  let a := if (M 96).val = 0 then C else transposeZ C
  let h := if (M 96).val = 0 then u else v
  .box a (item M T h)

theorem orient (hw : 0 < w) (h : Batch.results M 96 (Axes.values N x C)) :
    (if (M 96).val = 0 then C else transposeZ C) = Axes.oriented N x C := by
  have he : decode (M 96) = if Axes.swap N x C then 1 else 0 := h.1
  rw [stored hw he,Axes.orientEq]
  by_cases hs : Axes.swap N x C
  · simp [hs,hw.ne']
  · simp [hs]

theorem gatherEq (hw : 0 < w) (h96 : Batch.results M 96 (Axes.values N x C))
    (h114 : Batch.results M 114 (output N x C u v)) (T : Box.Store) :
    let b := Level.gather N T x (denominator N) (.box C u v)
    gather M T C u v = b.data ∧ b.reads = 8 := by
  dsimp only
  rw [gather,orient hw h96,Axes.select hw h96,read hw h114,Axes.gatherEq]
  exact ⟨rfl,rfl⟩

end Cells.PlaneRead
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
