import FastDirectPrecision
namespace Rectangles.Analysis.Digits.Fast.Direct
open Line Line.Fixed Safe Far Level Transfer
open Series (Fraction)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b l r : ℕ} {w p : Bool}

def onValid (N : ℕ) (R : Line.Reader) :=
  ∀ t m w p q, 0 < m → Nodal.valid N m q → ∀ i,
    ‖R t m w p q i - runJob N t m w p q i‖ ≤ stepSize (nodeBits N)

-- The extension is confined to this proof. No invalid inputs are sent to the executable.
theorem banks {R : Line.Reader} (hR : onValid N R) (hn : 2^32 ≤ N) (w p : Bool) :
    let L := balanced N
    let B := nodeBanks R N w p
    goodRows N L.leaf L.mid w p B.low ∧ goodRows N L.mid L.top w p B.mid ∧
      goodRows N L.top 0 w p B.high := by
  have hp : Line.precise N (Fixed.complete N R) := by
    intro t m u v q i
    unfold Fixed.complete
    split
    · next h => exact hR _ _ _ _ _ h.1 h.2 _
    · rw [sub_self,norm_zero]
      exact small _
  have hx := nodeBanksOK hp hn w p
  rw [Fixed.banksEq (Fixed.agreeComplete N R) hn w p] at hx
  exact hx

open Lean
set_option maxHeartbeats 24000000 in
run_cmd do
  Elab.Command.liftCoreM do
    Rectangles.RegReplay.specialize ``RegData.querySpec
      [(``Line.precise,``onValid),(``Line.nodeBanksOK,``banks)] `Reachable

theorem querySpec {R : ReadZ} (hn : 2^32 ≤ N) (hR : onValid N (reader b R))
    (w p : Bool) :
    let S := RegData.prepare N b R w p
    ∀ s l r : ℕ, s < grid N → r ≤ N.sqrt →
      ‖Series.val (Online.query S s l r) - Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤
        8*wideTol N s + stepSize (coeffBits N) :=
  Reachable.Rectangles.Analysis.Digits.Fast.RegData.querySpec hn hR w p

