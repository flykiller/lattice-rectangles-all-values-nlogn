import FastPoleCore
import FastRowCode
import FastSingleCore
import FastFractionBounds

namespace Rectangles.Analysis.Digits.Fast
open Line Level
namespace Interp
open Nodal (orders)
open Series (Fraction)
def both (n : ℕ) (h : Fin n → Fin orders) (N s a b c : ℕ) (p : Bool) (u : Bank n)
    (r : Row) (v : RowData) : Fraction × Fraction :=
  ((packet n h N s 2 a b c p u r v.second).out,
   (packet n h N s 1 a b c p u r v.first).out)

def convertRow (n : ℕ) (h : Fin n → Fin orders) (N s a b c : ℕ) (p : Bool) (u : Bank n) :
    RowOutput → Answer
  | .empty => .empty
  | .one i => .one i
  | .row r v => .row r v.powers (both n h N s a b c p u r v)

abbrev Input := Option (Bundle × RowsOut)

def convertSide (n : ℕ) (h : Fin n → Fin orders) (N s a b c : ℕ) (p : Bool) (u : Bank n) :
    Input → Output
  | none => none
  | some (t,z) =>
    let f := convertRow n h N s a b c p u
    some (t,f z.high,f z.mid,f z.low,f z.tail)

-- A caller can share the same bank across all intervals with the same precision.
def runWith (n : ℕ) (h : Fin n → Fin orders) (N s a b c : ℕ) (p : Bool)
    (u : Bank n) (v : Input × Input) : Output × Output :=
  let f := convertSide n h N s a b c p u
  (f v.1,f v.2)

end Interp
namespace InterpWidth
open TransferWidth (Fr)
def width (n L : ℕ) := 4*L+1+(L+1)*n

def colW (n L : ℕ) := InterpWidth.width n (7*(27*L))

def halfW (n L : ℕ) := 2*colW n L+9*L

def packetW (n L : ℕ) := 2*halfW n L+310*L

def AnswerOK (n L : ℕ) : Interp.Answer → Prop
  | .row _ _ v => Fr (packetW n L) v.1 ∧ Fr (packetW n L) v.2
  | _ => True

def EndOK (n L : ℕ) : Interp.Output → Prop
  | some (_,x,y,z,t) => AnswerOK n L x ∧ AnswerOK n L y ∧ AnswerOK n L z ∧ AnswerOK n L t
  | none => True

end InterpWidth
end Rectangles.Analysis.Digits.Fast
