import FastPoleConvert
import FastRowInputs

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level
open Interp (Ball)
open InterpWidth (packetW halfW colW AnswerOK EndOK)
open TransferWidth (Fr)
variable {L D N s n q a b c d : ℕ} {p : Bool} {T : RowTables}
  {h : Fin n → Fin Nodal.orders} {u : Interp.Bank n}

theorem poleLinear (n L : ℕ) (hl : 1 ≤ L) : packetW n L ≤ packetW n 1 * L := by
  unfold packetW halfW colW InterpWidth.width
  have hh : n ≤ L*n := by simpa using Nat.mul_le_mul_right n hl
  nlinarith only [hl,hh]

def poleColumns (L N a b : ℕ) (h : Fin n → Fin Nodal.orders) (u : Interp.Bank n)
    (x : Series.Fraction) (v : Series.Tail) :=
  Fr (colW n L) (Interp.column n h N a b u.rot x v.plain).out ∧
  Fr (colW n L) (Interp.column n h N a b u.rot x v.weighted).out

theorem poleHalf {x : Series.Fraction} {v : Series.Tail} {f g : Ball}
    (hl : 3 ≤ L) (hf : Fr (4*L) f.out) (hg : Fr (4*L) g.out)
    (hv : poleColumns L N a b h u x v) :
    Fr (halfW n L) (Interp.half n h N a b u x f g v).out :=
  ((hf.mul hv.1).add (hg.mul hv.2)).up (by unfold halfW; omega)

def poleInputs (L N s d a b c : ℕ) (p : Bool) (h : Fin n → Fin Nodal.orders)
    (u : Interp.Bank n) (r : Row) (v : Series.Packet) :=
  Fr (4*L) (Interp.weight N p (Line.index r v.key.atTerm)).out ∧
  Fr (4*L) (Interp.slopeZ N p r).out ∧
  poleColumns L N a b h u (Series.opposite v.key.offset) v.left ∧
  poleColumns L N a b h u v.key.offset v.right ∧
  (∀ side, Fr (122*L) (Interp.inverseStep N s d a u.scalars r side).out) ∧
  Fr (56*L) (Interp.exactZ c v.term).out

theorem polePacketBound {r : Row} {v : Series.Packet} (hl : 3 ≤ L)
    (hv : poleInputs L N s d a b c p h u r v) :
    Fr (packetW n L) (Interp.packet n h N s d a b c p u r v).out := by
  obtain ⟨hx,hy,h1,h2,hg,ht⟩ := hv
  have hy' : Fr (4*L) (Interp.slopeZ N p r).neg.out := oppositeBound hy
  have hleft := poleHalf hl hx hy' h1
  have hright := poleHalf hl hx hy h2
  exact ((((hg true).mul hleft).add ht).add ((hg false).mul hright)).up (by unfold packetW; omega)

theorem bothPoles {r : Row} {v : RowData} (hl : 3 ≤ L)
    (h1 : poleInputs L N s 1 a b c p h u r v.first)
    (h2 : poleInputs L N s 2 a b c p h u r v.second) :
    AnswerOK n L (Interp.convertRow n h N s a b c p u (.row r v)) :=
  ⟨polePacketBound hl h2,polePacketBound hl h1⟩

theorem poleAnswer (ht : T.powers = makePowers N n) (hw : packetW n L ≤ D)
    {z : RowOutput} (hz : fromRow N s n p T z)
    (hv : AnswerOK n L (Interp.convertRow n h N s a b c p u z)) :
    answerInput D n N (Interp.convertRow n h N s a b c p u z) := by
  cases z with
  | empty => trivial
  | one => exact hz
  | row r v =>
    obtain ⟨hr,hm⟩ := selectedPowers ht hz
    simp only [Interp.convertRow,AnswerOK] at hv
    exact ⟨hr,hm,hv.1.up hw,hv.2.up hw⟩

def bundleAt (D n q : ℕ) : Interp.Input → Prop
  | none => True
  | some (t,_) => bundleInput D n q t

theorem poleEnd (ht : T.powers = makePowers N n) (hw : packetW n L ≤ D)
    {z : Interp.Input} (hz : fromSide N s n p T z) (hb : bundleAt D n q z)
    (hv : EndOK n L (Interp.convertSide n h N s a b c p u z)) :
    beforeSingle D n q N (Interp.convertSide n h N s a b c p u z) := by
  match z with
  | none => trivial
  | some (t,v) =>
    rw [fromSide] at hz
    simp only [Interp.convertSide,EndOK] at hv
    exact ⟨hb,poleAnswer ht hw hz.1 hv.1,poleAnswer ht hw hz.2.1 hv.2.1,
      poleAnswer ht hw hz.2.2.1 hv.2.2.1,poleAnswer ht hw hz.2.2.2 hv.2.2.2⟩

end Rectangles.Analysis.Digits.Fast.RegularCount
