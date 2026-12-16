import FastCatalogArithmetic
import FastTransferMatrix
import FastCatalogBits
namespace Rectangles.Analysis.Digits.Fast.Catalogue
open Line Line.Fixed Safe Far Finset
open Nodal (orders)
open Series (Fraction asC)
open Parts (plus plusEq timesQ timesQEq minus minusEq integer integerEq dyadic dyadicEq powerQ powerQEq)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k m q : ℕ}


-- Direct indexing avoids traversing the nested literal for every evaluation.
def abscissae : Array ℕ := #[73,659,1829,3583,5918,8833,12323,16384,21014,26205,31952,38250,45090,52465,60368,68788,77717,87145,97062,107455,118314,129626,141380,153560,166155,179150,192530,206281,220387,234833,249602,264677,280043,295681,311575,327706,344056,360609,377343,394242,411287,428457,445734,463100,480533,498016,515527,533049,550560,568043,585476,602842,620119,637289,654334,671233,687967,704520,720870,737001,752895,768533,783899,798974,813743,828189,842295,856046,869426,882421,895016,907196,918950,930262,941121,951514,961431,970859,979788,988208,996111,1003486,1010326,1016624,1022371,1027562,1032192,1036253,1039743,1042658,1044993,1046747,1047917,1048503]

set_option maxHeartbeats 2400000 in
theorem abscissaEq (i : Transfer.I) : abscissae.getD i.val 0 = Wide.numerator i := by
  fin_cases i <;> rfl

