import FastCellReserved

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N x : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.Corner
open Line Line.Fixed Level
variable {C : ChartZ} {u : Box.Block} {h : Nodal.Address}

def coord (p q : Formula Arg) : Formula Arg :=
  let t := Formula.input Arg.flag
  let a := Formula.input Arg.a
  let b := Formula.input Arg.b
  Formula.clamp (Formula.input Arg.start+choose t b a*p+choose t a b*q)

def terms : List (Formula Arg) :=
  [coord (.input .px) (.input .py),coord (.input .qx) (.input .qy),
    coord (.input .zx) (.input .zy)]

def values (A : ChartZ) (h : Nodal.Address) (u : Box.Block) : List ℤ :=
  [((cornerAt A u (left u h)).data:ℤ),((cornerAt A u (left u h+1)).data:ℤ),
    ((cornerAt A u (right u h-1)).data:ℤ)]

theorem evaluated (N x : ℕ) (C : ChartZ) (h : Nodal.Address) (u : Box.Block) :
    terms.map (Formula.eval (inputs N x C h u)) = values (Axes.oriented N x C) h u := by
  rw [Axes.orientEq]
  by_cases hs : Axes.swap N x C <;>
    simp [terms,coord,choose,inputs,hs,values,point,transposeZ,cornerAt,Series.get]

theorem valid (N x : ℕ) (C : ChartZ) (h : Nodal.Address) (u : Box.Block) :
    Batch.valid (inputs N x C h u) terms := by
  simp [Batch.valid,terms,coord,choose]

def run := Batch.fragment addr 133 terms
def base := Batch.scale 151 terms + 3

def tips (M : Mem w) : Tips :=
  if (M 122).val = 0 then .empty else
  if (M 123).val = 0 then .one (M 133).val else .many (M 133).val (M 134).val (M 135).val

theorem collapse (l r x y z a b d : ℕ) :
    (if r ≤ l then Tips.empty else if r ≤ l+1 then Tips.one x else Tips.many x y z) =
    ((if r ≤ l then ⟨Tips.empty,a⟩ else if r = l+1 then ⟨Tips.one x,b⟩
      else ⟨Tips.many x y z,d⟩) : Series.Counted Tips).data := by
  split_ifs <;> first | rfl | exfalso; omega

theorem read (hw : 0 < w) (hp : Positions.Correct M (left u h) (right u h))
    (hv : Batch.results M 133 (values C h u)) :
    tips M = (Level.corners C h u).data := by
  obtain ⟨h0,h1,h2,_⟩ := hv
  rw [tips,uintOfDecoded hw h0,uintOfDecoded hw h1,uintOfDecoded hw h2]
  simp only [hp.none,hp.single]
  let l := left u h
  let r := right u h
  exact collapse l r (cornerAt C u l).data (cornerAt C u (l+1)).data
    (cornerAt C u (r-1)).data 2 (2+(cornerAt C u l).reads)
    (2+(cornerAt C u l).reads+(cornerAt C u (l+1)).reads+(cornerAt C u (r-1)).reads)

theorem machine (g : Size N w a c) (hs : Ready m N s M)
    (hc : Batch.results M 88 (Axes.chartFields C))
    (hf : Batch.results M 96 (Axes.values N x C))
    (hp : Positions.Correct M (left u h) (right u h))
    (hi : Batch.results M 127 (valuesAt M u))
    (hb : Axes.Bounds N x C) (hu : Small N u) (hd : base ≤ c) :
    run.Works a c m N s M (fun T ↦
      tips T = (Level.corners (Axes.oriented N x C) h u).data ∧
        Stable M T 133 (Batch.depth terms)) := by
  refine (Batch.works terms g hs (load g.positiveWidth hc hf hp hi)
    (valid N x C h u) (bounded hb hu h) (by decide) (by decide) hd).weaken ?_
  intro T hx
  obtain ⟨he,hz⟩ := hx
  rw [evaluated] at he
  exact ⟨read g.positiveWidth (hp.keep hz (by decide)) he,hz⟩

end Cells.Corner
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
