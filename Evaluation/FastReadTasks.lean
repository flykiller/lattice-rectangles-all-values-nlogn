import FastReadJob

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

namespace Route
open Calc Level
variable {N s d e : α → ℕ} {a : α → NearPacket} {t : α → Bundle}
variable {v : α → Option SmallPart} {q : ℕ}

theorem JobView.eq {u z : α → Level.Job} (h : JobView W u)
    (e : ∀ x, u x = z x) : JobView W z := (funext e) ▸ h

theorem dispatch (g : Grid W.env N s) (hd : Num W.env d) (h : Near W k q a) :
    JobView W (fun x ↦ Level.dispatch (N x) (s x) (d x) (a x)) := by
  obtain ⟨b,c,z,t,he,hb,_,_,ht⟩ := h
  have x := Z.select (p:=fun x ↦ b x = true) hb g.sample.val (slope g hd)
  have y := Z.select (p:=fun x ↦ b x = true) hb g.grid.val
    ((Z.const 2).mul (cellCount g hd))
  apply (tasks x y ht).eq
  intro i
  simp only [he i]
  by_cases hh : b i = true <;> simp only [hh,↓reduceIte] <;> rfl

theorem sectionJob (g : Grid W.env N s) (hd : Num W.env d) (h : Section W k q v) :
    JobView W (fun x ↦ Level.partJob (N x) (s x) (d x) (v x)) := by
  obtain ⟨active,far,near,he,ha,_,hn⟩ := h
  apply (mask ha (dispatch g (localSize g hd) hn)).eq
  intro x
  simp only [he x]
  by_cases hr : active x = true <;> simp only [hr,↓reduceIte] <;> rfl

structure Jobs (W : World α) (N s e : α → ℕ) (u : α → Bundle) : Prop where
  high : JobView W (fun x ↦ partJob (N x) (s x) (width (N x) 4) (u x).high)
  mid : JobView W (fun x ↦ partJob (N x) (s x) (width (N x) 3) (u x).mid)
  low : JobView W (fun x ↦ partJob (N x) (s x) (width (N x) 2) (u x).low)
  last : JobView W (fun x ↦ leafJob (N x) (s x) (e x) (u x).tail)

theorem jobs (g : Codec.Sizes W N s) (i : Num W.env e) (h : BundleView W k q t) :
    Jobs W N s e t :=
  ⟨sectionJob g.grid g.high h.high,sectionJob g.grid g.mid h.mid,
    sectionJob g.grid g.grid.width h.low,
    tasks g.grid.sample.val g.grid.grid.val (translate (g.grid.block i) h.tips)⟩

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
