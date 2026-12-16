import FastFieldCore
namespace Rectangles.Analysis.Digits.Fast.Online
open Line
def chartSize (C : ChartZ) := 1 + C.s.A + C.s.B + C.s.a.natAbs + C.s.b.natAbs +
  C.j.natAbs + C.k.natAbs + C.o.1.natAbs + C.o.2.natAbs

end Rectangles.Analysis.Digits.Fast.Online
