import FastTransferRoll
namespace Rectangles.Analysis.Digits.Fast.Transfer
open Line Line.Fixed Safe Far Finset Polynomial
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {N s m b : ℕ}

open _root_.Rectangles.Analysis.Tree

-- Child errors are carried by seedOK. The new data are rounded at the reader
-- and again after the exact integer matrix product.
theorem transferError {d D : ℕ} {w p : Bool} {xs : List ℕ} {R : ReadZ} {C : ChildZ}
    (hn : 2 ≤ N) (hd : 0 < d) (hv : d ∣ D) (hm : 0 < m) (hk : m ≤ 2*N.sqrt)
    (hw : Line.spans N d D m) (hdv : leafM N ∣ d) (hR : Line.precise N (reader b R))
    (hf : seedOK N d m w p xs (feedOf N (view (coeffBits N+2) C)))
    (hs : s < grid N) (j : ℕ) (hj : 0 < j) (hr : j*d ≤ N.sqrt) :
    let k := coeffBits N+2
    let P := (rolled line b k N d D m w p R C j).getD (cell N s m) []
    let S := outside N s m (start D (j*d)) (j*d)
    P.map Prod.fst = xs ++ [m] ∧
      ‖stackEval N s (decode k P) - ∑ i ∈ S, Far.targetRow N s w p i‖ ≤
        S.card*(wideTol N s/N.sqrt) := by
  intro k P S
  have hh := nodeRolledOK hn hd hv hm hk hw hdv hR hf hs j hj hr
  have he : decode k P =
      (nodeRolled N d D m w p (reader b R) (view k C) j).getD (cellNumber N s m) [] := by
    unfold P
    rw [← getEq,cellEq,rolledEq]
  change ((nodeRolled N d D m w p (reader b R) (view k C) j).getD
    (cellNumber N s m) []).map Prod.fst = _ ∧ Line.accurate N s w p S _ at hh
  rw [← he] at hh
  exact ⟨by simpa [decode,Function.comp_def] using hh.1,hh.2⟩

end Rectangles.Analysis.Digits.Fast.Transfer
