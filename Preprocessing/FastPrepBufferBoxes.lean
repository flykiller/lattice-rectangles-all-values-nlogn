import FastPrepTallyRead

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 158000

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace Frame
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


variable {A : α → Array γ} {e : Codec γ}

variable {δ : Type} {d : Codec δ} {a' : α → γ} {b' : α → δ} {deflt : γ}

namespace Buffer
variable {zs : α → List ℤ} {b : α → ℕ} {l : ℕ}

variable {b' : α → ℕ} {u' : γ → ℕ} {v' : δ → ℕ}

theorem plan : Fold Codec.plan Online.planSize 0 := by
  apply scalar
  intro α W x s
  obtain ⟨b,t,c,g,j,he,hb,_,hc,_⟩ := Codec.planCases s.view
  apply (Num.select (p := fun y ↦ b y) hb hc.both (Num.const 0)).eq
  intro y
  rw [he]
  cases b y <;> rfl

theorem index : Fold Codec.indexes (Online.square Online.planSize) 4 :=
  plan.plane (.flat .empty)

theorem plans : Fold Codec.indices Online.maxChart 14 :=
  (index.pair (index.pair index)).via (fun v : Level.Indices ↦ (v.high,v.mid,v.low))

theorem vector : Fold Codec.vec Online.mag 0 := by
  apply scalar
  intro α W x s
  exact V.mag (u := x) s.view

theorem block : Fold Codec.block Online.blockCap 4 :=
  (((vector.plane 0).second Codec.vecList).second (Codec.unsigned.array 0)).via
    (fun v : Box.Block ↦ (v.ranks,v.reserved,v.sums))

theorem rows : Fold Codec.rows (Online.square Online.pairCap) 13 :=
  (block.pair block).plane (Box.empty,Box.empty)

theorem page : Fold Codec.page Online.pageCap 21 :=
  ((rows.plane #[]).plane #[]).via (fun v : Box.PageZ ↦ v.pages)

theorem boxes : Fold Codec.boxes Online.boxCap 25 :=
  page.plane ⟨#[],#[]⟩

end Buffer
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
