import MatrixResult

namespace Rectangles.Analysis.Digits.Fast.Catalogue.Mass
open Line Finset Polynomial
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

attribute [local irreducible] matrixBits

theorem exactOrder : Nodal.orders = 128 :=
  (congrArg (fun m => Nodal.stepsFor m + 1) exactBits).trans Nodal.sizeAt119.1

theorem exactQ : Build.Q = 768 :=
  (congrArg (fun m => 6 * (Nodal.stepsFor m + 1)) exactBits).trans Nodal.sizeAt119.2

theorem executableBits : bitsQ columns = 119 := bitsEq.trans exactBits

theorem executableOrder : Nodal.stepsFor (bitsQ columns) + 1 = 128 :=
  orderEq.trans exactOrder
end Rectangles.Analysis.Digits.Fast.Catalogue.Mass
