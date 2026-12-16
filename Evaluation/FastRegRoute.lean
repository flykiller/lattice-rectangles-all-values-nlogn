import FastRegProducts
import FastRegEligible

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level
open TransferWidth (Fr Scalar)
open CyclicRow.Width (Small)
open Series (Fraction)
open Interp (Ball)
variable {L n N s a b i D : ℕ} {u : Vector VecZ n} {v : Fin n → VecZ}
  {z : VecZ} {r : Row} {q : Fraction × Fraction}

abbrev Pairs := List (ℤ × ℤ)
def Safe (L : ℕ) (ps : Pairs) := ∀ p ∈ ps, PairFits L p

theorem Safe.append {x y : Pairs} (hx : Safe L x) (hy : Safe L y) : Safe L (x ++ y) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (hx p) (hy p)

theorem Safe.up {x : Pairs} (hx : Safe L x) (hle : L ≤ D) : Safe D x :=
  fun p hp => (hx p hp).up hle

def rawPairs (N s i : ℕ) (t : ℤ) : Pairs :=
  let m : ℤ := denominator N
  let c : ℤ := Nat.clog 2 (N+2)
  let d := (s:ℤ)*i-t*m
  [(2,c),(i,2*c+69),((i:ℤ)*(2*c+69),m),(s,i),(t,m),(d,9),(d*9,Short.modulus N)]

theorem rawSafe (h : Geometry L N s r) (hi : i ≤ N.sqrt) {t : ℤ}
    (ht : Scalar (6*L) t) : Safe (11*L+3) (rawPairs N s i t) := by
  have hl := h.room
  have hd := scalarNat h.grid
  have hm : Scalar L (Short.modulus N) := by
    simpa only [Short.modulus,denominator,Nat.cast_pow,Nat.cast_ofNat] using hd
  have hi' := scalarNat (hi.trans h.size)
  have hc := scalarNat (h.prec.trans Nat.lt_two_pow_self.le)
  have ht2 : Scalar 1 2 := by unfold Scalar CyclicRow.Width.Small; decide
  have ht9 : Scalar 4 9 := by unfold Scalar CyclicRow.Width.Small; decide
  have ht69 : Scalar 7 69 := by unfold Scalar CyclicRow.Width.Small; decide
  have hb := (ht2.prod hc).sum (ht69.up (by omega))
  have hs := scalarNat h.sample
  have hx := (hs.prod hi').up (show L+L ≤ 6*L+L by omega)
  have hy := hx.diff (ht.prod hd)
  intro p hp
  simp only [rawPairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (pair ht2 hc).up (by omega)
  · exact (pair hi' hb).up (by omega)
  · exact (pair (hi'.prod hb) hd).up (by omega)
  · exact (pair hs hi').up (by omega)
  · exact (pair ht hd).up (by omega)
  · exact (pair hy ht9).up (by omega)
  · exact (pair (hy.prod ht9) hm).up (by omega)

def phasePairs (N s i : ℕ) (t : ℤ) (T : Regular.Bank) : Pairs :=
  rawPairs N s i t ++ ops .product ⟨T.scale,8⟩
    (Interp.exactZ 0 (Series.rawPhase N s (denominator N) i t))

theorem phaseSafe (h : Geometry L N s r) (g : Tables L n a b z v u)
    (hi : i ≤ N.sqrt) {t : ℤ} (ht : Scalar (6*L) t) :
    Safe (inputWidth n L) (phasePairs N s i t (bank n N a b z v u)) := by
  have hl := h.room
  have ha := g.bits
  have hz : Fits L ⟨(bank n N a b z v u).scale,8⟩ :=
    ⟨ratioBound g.scale (by decide : 0 < 1) (Nat.one_le_two_pow (n:=0)) (by omega),
     Nat.le_trans (by decide : 8 ≤ 2^3) (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have hw := (lower n L).1
  exact ((rawSafe h hi ht).up hw).append
    (Safe.up (opSafe .product hz (exactInput (h.raw hi ht))) (by omega))

def rowReplay (n N s : ℕ) (w p : Bool) (T : Regular.Bank)
    (r : Row) (m : Array ℕ) (q : Fraction × Fraction) : Fraction × Pairs :=
  let x := Regular.phaseZ N s r.start r.base T
  let y := Regular.phaseZ N s r.step r.delta T
  let e := Expr.loop n T.data m x y (Interp.weight N p r.start) (Interp.slopeZ N p r)
  let v : Ball := ⟨Regular.pole w q,0⟩
  ((v.plus e.run).out, phasePairs N s r.start r.base T ++ phasePairs N s r.step r.delta T ++
    e.products ++ ops .plus v e.run)

theorem rowReplayEq (n N s : ℕ) (w p : Bool) (T : Regular.Bank) (r : Row)
    (m : Array ℕ) (q : Fraction × Fraction) :
    (rowReplay n N s w p T r m q).1 = Regular.row n N s w p T (.row r m q) := by
  simp only [rowReplay,Regular.row,Regular.merge,Regular.evaluate,Expr.loop_run]

def rowWidth (n L D : ℕ) := D + seriesWidth n (inputWidth n L) + 2
def rowProducts (n : ℕ) := 7 * outer n + 33

theorem rowCost (h : Geometry L N s r) (g : Tables L n a b z v u) (w p : Bool) (d : ℕ)
    (hq : Fr D q.1 ∧ Fr D q.2) :
    let T := bank n N a b z v u
    let m := (takePowers (makePowers N n) d n).data
    let y := rowReplay n N s w p T r m q
    y.1 = Regular.row n N s w p T (.row r m q) ∧ Fr (rowWidth n L D) y.1 ∧
    y.2.length ≤ rowProducts n ∧ Safe (rowWidth n L D) y.2 := by
  intro T m y
  have he := rowReplayEq n N s w p T r m q
  have hready := ready h g p d
  have hi := productBound hready
  have ht := evaluateBound h g p d
  have hpole : Fits D ⟨Regular.pole w q,0⟩ := ⟨poleBound w hq,Nat.zero_le _⟩
  have hw : inputWidth n L ≤ rowWidth n L D := by
    unfold rowWidth seriesWidth Expr.width
    omega
  have hv : seriesWidth n (inputWidth n L) ≤ rowWidth n L D := by unfold rowWidth; omega
  refine ⟨he, he.symm ▸ (rowBound h g w p d hq).up (Nat.le_succ _), ?_, ?_⟩
  · simp only [y,rowReplay,List.length_append]
    change 14 + 14 + _ + 5 ≤ _
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hi.2.1 28) (Nat.le_refl 5))
      (by unfold rowProducts; omega)
  · simp only [y,rowReplay,Expr.loop_run]
    exact ((((phaseSafe h g h.start h.base).up hw).append
      ((phaseSafe h g h.step h.delta).up hw)).append (Safe.up hi.2.2 hv)).append
      (opSafe .plus hpole ht)

#print axioms rowCost
end Rectangles.Analysis.Digits.Fast.RegularCount
