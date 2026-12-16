import FastLedgerConvolveStore

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Convolve
open Line.ZTransform Strand Ledger.Axes
variable {d' e' r l b H A : ℕ} {dir : Bool}
variable {J : α → Job}

theorem length (D : Job) : (storage.pack D).length = 2145*D.shape.size+67 := by
  change ((allCode.pair Codec.vecList).pack (all D,D.result)).length = _
  simp only [allCode,all,pair,pairCode,Codec.pairLength,Axes.length,Strand.vectorWords,
    Job.result,Array.size_ofFn,Task.span,Job.left,Job.right,Job.inverse]
  omega

theorem cost (D : Job) (P : ℕ) (hp : 0 < P) (hs : 0 < D.shape.size)
    (hl : Nat.log 2 D.shape.size ≤ P) (hd : D.shape.dims.length ≤ P+1) :
    time P D ≤ 24008*(D.shape.size*P) := by
  have hc : charge P D ≤ 8000*(D.shape.size*P) := by
    refine Axes.overall (B:=D.left) hs hl ?_ le_rfl hp
    rw [Task.steps,Task.route,List.length_reverse]
    exact hd
  rw [time,stageCost]
  have hu := Nat.le_mul_of_pos_right D.shape.size hp
  omega

def recipe := Codec.unsigned.pair storage
def page (D : Job) := (Tensor.delta D.shape,D)
def effort (P : ℕ) (D : Job) := 2*D.shape.dims.reverse.length+3+time P D+1

theorem measure : Measured recipe := Measured.pair measured _

theorem pageSize (D : Job) : (recipe.pack (page D)).length = 2145*D.shape.size+69 := by
  rw [recipe,page,Codec.pairLength,FixedWidth.unsigned,length]
  dsimp only
  omega

theorem pageTime (D : Job) (P : ℕ) (hp : 0 < P) (hs : 0 < D.shape.size)
    (hl : Nat.log 2 D.shape.size ≤ P) (hd : D.shape.dims.length ≤ P+1) :
    effort P D ≤ 24016*(D.shape.size*P) := by
  have hc := cost D P hp hs hl hd
  rw [effort,List.length_reverse]
  have hu := Nat.le_mul_of_pos_left P hs
  omega

theorem groupTime (hk : 0 < k) (A B H : ℕ) (f g : Poles.U k → Digits.Code)
    (hn : 2^32 ≤ N) (he : k < Group.Factors.span N) :
    effort (precision N) (group hk A B H f g) ≤ 24016*(k.totient*precision N) := by
  obtain ⟨_,_,_,_,hp⟩ := Group.Factors.limits hn
  have hu := Machine.Mixed.sizeEq hk (Machine.Mixed.radix hk)
  rw [← hu]
  apply pageTime _ _ (precisionPos N)
  · rw [show (group hk A B H f g).shape=(Machine.Mixed.radix hk).shape from rfl,hu]
    exact Nat.totient_pos.mpr hk
  · rw [show (group hk A B H f g).shape=(Machine.Mixed.radix hk).shape from rfl,hu]
    exact (Nat.log_le_clog _ _).trans ((Nat.clog_mono_right _
      ((Nat.totient_le k).trans he.le)).trans hp)
  · exact (Group.Combine.numBound hk).trans
      (Nat.add_le_add_right ((Group.Factors.arityLe he).trans hp) _)

end Convolve
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
