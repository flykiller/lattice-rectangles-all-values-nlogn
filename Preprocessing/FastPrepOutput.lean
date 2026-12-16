import FastPrepDynamic

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace Frame
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}

theorem writeSeries (h : X.Address n) (hn : Num X.world.env n) (hf : Z (SeriesWork.env X.world) f) :
    X.Builds (X.putAt n f) (fun x ↦ precision (X.N x)) := by
  obtain ⟨u,L,C,hu⟩ := (World.realize hn.val).build 20 le_rfl
  obtain ⟨z,R,D,hz⟩ := (SeriesWork.realize hf).build 21 (by decide)
  refine ⟨u.seq (z.seq (put 20 21)),max L R,max C D,?_⟩
  intro x hs hl w a c s M hc g hr hm
  have ht := hs.large
  have hx : X.world.loaded x (X.space x) M := ⟨hs,rfl,hm⟩
  obtain ⟨y,T,b,hb,hb',hy,he,hk⟩ := hu x (show L ≤ X.N x by omega) (by omega) g hr hx
  obtain ⟨r,U,d,hd,hd',hr',he',hk'⟩ :=
    hz x (show R ≤ X.N x by omega) (by omega) g hy (X.world.keep le_rfl hx hk)
  have he₀ : U 20 = (n x:Word w) := by
    rw [hk' 20 (by decide) (Or.inl (by decide)),he,Int.cast_natCast]
  obtain ⟨lo,hi⟩ := h x hs
  obtain ⟨v,V,j,hv,hj,hv',rfl⟩ := putSpec (a := a) (c := c) ht hr'
    (by omega : 20 < X.N x) (by omega : 21 < X.N x) lo hi he₀
  refine ⟨_,_,_,hb.seq (hd.seq hv),?_,hv',?_⟩
  · simp only [Fragment.seq,Nat.add_mul]
    have hp := precisionPos (X.N x)
    exact Nat.add_le_add (hb'.trans (Nat.le_mul_of_pos_right _ hp))
      (Nat.add_le_add hd' (hj.trans (Nat.le_mul_of_pos_right _ hp)))
  · rw [he']
    exact ((hm.keep le_rfl hk ht).keep (by decide) hk' ht).write hs h f


theorem Located.series (h : X.Located n (fun _ ↦ 1))
    (hf : Z (SeriesWork.env (X.before n)) f) :
    X.Saves n (fun x ↦ [f x]) (fun x ↦ precision (X.N x)) :=
  writeSeries (h.address (fun _ ↦ by decide)) (h.full.number h.start)
    (SeriesWork.transport h.full hf)

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
