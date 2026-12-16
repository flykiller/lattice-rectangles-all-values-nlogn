import FastReadLocate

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
variable {C : α → ChartZ} {a : α → Nodal.Address} {u : α → Box.Block} {l r : α → ℕ}

theorem one (x : Num W.env n) : Codec.tips.view W (fun t ↦ .one (n t)) :=
  ⟨Codec.flag.const W true,Codec.flag.const W false,x,Num.const 0,Num.const 0⟩

theorem many (a : Num W.env n) (b : Num W.env l) (c : Num W.env r) :
    Codec.tips.view W (fun t ↦ .many (n t) (l t) (r t)) :=
  ⟨Codec.flag.const W true,Codec.flag.const W true,a,b,c⟩

theorem rank (t : Codec.block.view W u) (i : Num W.env n) :
    Num W.env (fun x ↦ (u x).ranks.getD (n x) 0) :=
  Codec.atIndex (d:=Codec.unsigned) (e:=0) (v:=fun x ↦ (u x).ranks) t.1 i 0

theorem corner (c : Chart W.env C) (t : Codec.block.view W u) (i : Num W.env n) :
    Num W.env (fun x ↦ (cornerAt (C x) (u x) (n x)).data) := by
  have v : V W.env (fun x ↦ (u x).reserved.getD (n x) 0) :=
    Codec.atIndex (d:=Codec.vec) (e:=0) (v:=fun x ↦ (u x).reserved) t.2.1 i 0
  exact ((c.origin.re.add (c.a.mul v.re)).add (c.b.mul v.im)).toNat

theorem cornersView (c : Chart W.env C) (t : Codec.block.view W u)
    (h : Codec.address.view W a) :
    Codec.tips.view W (fun x ↦ (Level.corners (C x) (a x) (u x)).data) := by
  have i := rank t (n:=fun x ↦ (a x).first) h.2.1
  have j := rank t (n:=fun x ↦ (a x).stop) h.2.2
  have z := corner c t i
  have y := corner c t (i.add (Num.const 1))
  have b := corner c t (j.sub (Num.const 1))
  have p := Codec.tips.select (same j (i.add (Num.const 1))) (one z) (many z y b)
  apply Codec.tips.eq (Codec.tips.select (le j i) (Codec.tips.const W .empty) p)
  intro x
  by_cases hh : (u x).ranks.getD (a x).stop 0 ≤ (u x).ranks.getD (a x).first 0
  · simp only [Level.corners,Series.get,hh,↓reduceIte]
  · by_cases hb : (u x).ranks.getD (a x).stop 0 = (u x).ranks.getD (a x).first 0 + 1 <;>
      simp only [Level.corners,Series.get,hh,hb,Nat.not_succ_le_self,↓reduceIte]

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
