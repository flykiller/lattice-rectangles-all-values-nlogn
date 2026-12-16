import FastCalcScales
import FastCenterTerm

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open Series
variable {N s a b c : α → ℕ} {k : ℕ} {r : α → Row} {packet : α → Packet}
variable {h : Fin k → Fin Nodal.orders} {bank : α → Interp.Bank k}

structure PacketData (E : α → ι → ℤ) (h : Fin k → Fin Nodal.orders)
    (packet : α → Packet) : Prop where
  atTerm : Num E (fun x ↦ (packet x).key.atTerm)
  offset : F E (fun x ↦ (packet x).key.offset)
  den : ∀ x, 0 ≤ (packet x).key.offset.den
  height : Z E (fun x ↦ 2^levelIndex (packet x).key.offset)
  left : TwoColumns E h (fun x ↦ (packet x).left)
  term : V E (fun x ↦ (packet x).term)
  right : TwoColumns E h (fun x ↦ (packet x).right)

structure Rotations (E : α → ι → ℤ) (bank : α → Interp.Bank k) : Prop where
  roots : Roots E (fun x ↦ (bank x).rot)
  factors : Scales E (fun x ↦ (bank x).scalars)

theorem PacketData.value (d : PacketData E h packet) (g : Grid E N s)
    (ha : Z E (fun x ↦ 2^a x)) (hb : Z E (fun x ↦ 2^b x)) (hc : Z E (fun x ↦ 2^c x))
    (u : Rotations E bank) (line : LineData E r) (q : ℕ) (p : Bool) :
    B E (fun x ↦ Interp.packet k h (N x) (s x) q (a x) (b x) (c x) p
      (bank x) (r x) (packet x)) := by
  have x := g.weight (line.index d.atTerm) p
  have y := g.slope line p
  have l := d.left.half g ha hb u.roots d.offset.opposite d.den
    (oppositeHeight d.height) x y.neg
  have r' := d.right.half g ha hb u.roots d.offset d.den d.height x y
  have inv := u.factors.inverseStep g line ha q
  exact (((inv true).product l).plus (B.exactZ d.term hc)).plus ((inv false).product r')

theorem Num.min (a : Num E n) (b : Num E m) : Num E (fun x ↦ Min.min (n x) (m x)) :=
  (a.sub (a.sub b)).eq (fun _ ↦ by omega)

theorem Grid.ratio (g : Grid E N s) (l : LineData E r) :
    F E (fun x ↦ Series.ratio (N x) (s x) (Level.denominator (N x)) (r x)) :=
  F.ratioZ (g.phase l.start l.base) (g.phase l.step l.delta)

theorem F.closest {z : α → Fraction} (d : F E z) (l : Num E n) :
    Num E (fun x ↦ Series.closest (z x) (n x)) := l.min (d.re.neg.round d.den).toNat

theorem F.move {z : α → Fraction} (d : F E z) (i : Num E n) :
    F E (fun x ↦ Series.move (z x) (n x)) := ⟨d.re.add (d.den.mul i.val),d.im,d.den⟩

abbrev key (N s : ℕ) (r : Row) := request N s (Level.denominator N) r

theorem keyDen (N s : ℕ) (r : Row) : 0 ≤ (key N s r).offset.den := by
  unfold key request Series.ratio Series.move Series.ratioZ
  dsimp only
  positivity

theorem center {table : α → Tables} {t : α → Center.Scales}
    (g : Grid E N s) (l : LineData E r) (ts : Scales E t) (p : Bool) (d : ℕ)
    (level : Z E (fun x ↦ 2^levelIndex (key (N x) (s x) (r x)).offset))
    (left : TwoColumns E h (fun x ↦ (pair (table x) (key (N x) (s x) (r x)).left).data))
    (right : TwoColumns E h (fun x ↦ (pair (table x) (key (N x) (s x) (r x)).right).data)) :
    PacketData E h (fun x ↦ (Center.run (t x) (N x) (s x) (Level.denominator (N x))
      (r x) p d (table x)).data) := by
  have z := g.ratio l
  have i := z.closest l.last
  exact ⟨i,z.move i,fun x ↦ keyDen (N x) (s x) (r x),level,left,ts.nearest g l i p d,right⟩

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
