import FastBoxStore
import FastTableLayout
import FastCatalogOrder
import FastCatalogField
namespace Rectangles.Analysis.Digits.Fast.Catalogue
open Line Line.Fixed Safe Far Finset
open Nodal (orders)
open Series (Fraction asC)
open Parts (plus plusEq timesQ timesQEq minus minusEq integer integerEq dyadic dyadicEq powerQ powerQEq)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k m q : ℕ}


open Build

def block (n q b N : ℕ) (W : Array ℕ) (z : Shape) (k : Key) (c : OrderCode) : Box.Block :=
  let p := arrange (2^z.1) (2^z.2) c
  let r := (splitRow (marked N z k) p 0).out
  let accum := fun i => Words.scanZ (encodeQ b ∘ field n q N W z k i) p 0
  ⟨p.toArray,r.1.toArray,r.2.toArray,Array.ofFn fun i => (accum i).toArray⟩

theorem encodedEq (n q b N : ℕ) (hn : n = orders) (hq : q = Q) (z : Shape) (k : Key)
    (t : Fin (numFields q n)) :
    encodeQ b ∘ field n q N (weights n q) z k t =
    encode b ∘ fields q n (growthR N) (Build.frame N z k) t := by
  funext x
  rw [Function.comp_apply,encodeQEq,fieldEq n q N hn hq]
  rfl

theorem blockEq (N : ℕ) (z : Shape) (k : Key) (c : OrderCode) (hc : 0 < c.1.1) :
    block D Q (Words.boxBits N) N (weights D Q) z k c = Box.rawBlock N z k c := by
  simp only [block,arrangeEq _ _ _ hc,markEq,encodedEq D Q _ N rfl rfl,Box.rawBlock]

theorem rowsEq (a b N : ℕ) (z : Shape) (k : Key) :
    rows a b (block D Q (Words.boxBits N) N (weights D Q) z k) =
    Box.fill a b (Box.rawBlock N z k) := by
  unfold rows Box.fill
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  funext t
  exact blockEq _ _ _ _ (by simp)

def bank (n q b N : ℕ) (dirs : ℕ → ℕ → Array VecZ) : Box.Store :=
  bankFrom N dirs (block n q b N (weights n q))

theorem bankEq (N : ℕ) :
    bank D Q (Words.boxBits N) N Box.angles = Box.model N := by
  simp only [bank,bankFrom,rowsEq,Box.model,show Short.radius N = Line.rad N by rfl]

