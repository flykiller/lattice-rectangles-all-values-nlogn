import FastReadTree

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

namespace Codec
open Calc RegularCount
open Nodal (orders)
variable {γ : Type} {v : α → γ} {N s : α → ℕ}

def both (d e : Codec γ) := (d.pair e).via (fun v ↦ (v,v))

def modes (d : Bool → Codec γ) := (d false).both (d true)

theorem mode {d : Bool → Codec γ} (t : (modes d).view W v) (b : Bool) :
    (d b).view W v := by
  cases b
  · exact t.1
  · exact t.2

def unitAt (f : ℕ → ℕ) := signed.via (fun n ↦ 2^f n)

def gridFields : Codec ℕ :=
  (((unsigned.via (fun n ↦ Nat.clog 2 (n+2))).both
    (unsigned.via Nat.sqrt)).both (unsigned.via Level.denominator)).both
    (((unsigned.via Short.radius).both (unsigned.via Short.width)).both (unitAt Box.bits))

def factor (n : ℕ) := 2^(Nat.clog 2 (n+2)/60)

def extraFields : Codec ℕ :=
  ((unsigned.via (fun n ↦ Level.width n 3)).both (unsigned.via (fun n ↦ Level.width n 4))).both
    (unsigned.via factor)

def headerFields := gridFields.both extraFields

structure Sizes (W : World α) (N s : α → ℕ) : Prop where
  grid : Grid W.env N s
  mid : Num W.env (fun x ↦ Level.width (N x) 3)
  high : Num W.env (fun x ↦ Level.width (N x) 4)
  factor : Num W.env (fun x ↦ Codec.factor (N x))

theorem headerSizes (h : headerFields.view W N) (hs : Num W.env s) : Sizes W N s :=
  ⟨⟨hs,h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2.1.1,h.1.2.1.2,h.1.2.2⟩,
    h.2.1.1,h.2.1.2,h.2.2⟩

noncomputable def shiftFields (w p : Bool) : Codec ℕ :=
  ((unitAt coeffBits).both (unitAt (fun n ↦ extra (turnBound n)))).both
    ((unitAt (fun n ↦ extra (regBoundAt n w))).both (unitAt (fun n ↦ extra (fldBoundAt n w p))))

theorem shifts {w p : Bool} (h : (shiftFields w p).view W N) : Adjusted W.env N w p :=
  ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩

def pointFields : Codec ℕ :=
  ((unitAt (fun n ↦ Single.bits n.sqrt (coeffBits n+7))).both
    (unitAt (fun n ↦ extra (1+2*n+1)))).both
      ((unitAt (fun n ↦ extra (1*(2*n)+2*n+1))).both (unitAt (fun n ↦ extra (2*(2*n)*(2*n)))))

theorem pointScale (t : pointFields.view W N) :
    PointScale W.env N (fun x ↦ Single.bits (N x).sqrt (coeffBits (N x)+7)) :=
  ⟨t.1.1,t.1.2,t.2.1,t.2.2⟩

end Codec
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
