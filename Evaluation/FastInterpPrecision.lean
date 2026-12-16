import FastInterpGeometry
namespace Rectangles.Analysis.Digits.Fast.InterpWidth
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open CyclicRow.Width (VectorFits powSmall)
open Tensor (Cap)
open TransferWidth
open Series (Fraction)
open Nodal (orders)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Direct.sources LeafBank.material RegData.vector
variable {N s b l r i m a d n q c t k j L D h u e f : ℕ} {w p : Bool}
open Tensor (capOne capTwo capFour)
open Online
variable {z : Row}

open Line.ZTransform (signedCap)
theorem roundedBound {v : VecZ} {y : ℂ} (ha : ‖unpack b v-y‖ ≤ stepSize b)
    (hy : ‖y‖ ≤ (m:ℝ)) (hm : Cap m e) (hw : e+1+b+2 ≤ L) : VectorFits L v := by
  apply CyclicRow.Width.vector (e:=L) _ le_rfl
  apply signedCap (B:=b) (c:=e+1) _ hw
  have hp : stepSize b ≤ 1 := by
    unfold stepSize
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have ht : 1+m ≤ 2^(e+1) := (capOne.plus hm).enlarge (by omega)
  exact (WidthProof.triangle (ha.trans hp) hy).trans (by exact_mod_cast ht)

theorem roots (a : ℕ) (j i : Fin orders) :
    VectorFits (a+3) (Interp.table orders (Interp.roots orders a) j i) := by
  apply roundedBound (Interp.rootError a j i) _ capOne (by omega)
  rw [unitPhase,Nat.cast_one]

theorem seeds (h : Data N L) (hd : d = 1 ∨ d = 2) (b : ℕ) :
    VectorFits (b+7*L) (Center.choose (Center.prepare N (denominator N) b) d) := by
  have hl := h.room
  have hp : Cap ((Center.size N (denominator N)*1)^d) (6*L) := by
    rw [mul_one]
    rcases hd with rfl|rfl
    · rw [pow_one]; exact h.center.enlarge (by omega)
    · rw [sq]; exact (h.center.times h.center).enlarge (by omega)
  apply roundedBound (Center.seedGood N (denominator N) b hd) _ hp (by omega)
  rw [norm_pow,Nat.cast_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Center.baseGood N (denominator N)).bounded d

noncomputable def tables (N c : ℕ) : RowTables :=
  ⟨CyclicRow.build N 1,CyclicRow.build N 2,makePowers N orders,Center.init N (denominator N) c⟩
noncomputable def digits (N c : ℕ) := c+extra (rotateCap orders id N (tables N c))

theorem stored (h : Data N L) (hd : d = 1 ∨ d = 2) (p : Bool) :
    let T := CyclicRow.build N d
    Cap (seriesCap orders id (if p then T.weighted else T.plain)) (4*L) := by
  have he : CyclicRow.build N d = CyclicRow.tables orders N d rfl := by
    rw [CyclicRow.buildEq N hd,CyclicRow.tablesEq N hd]
  rw [he]
  cases p <;> exact storedCap h.room h.orderCap h.row hd _

theorem packetBudget (h : Data N L) (hd : d = 1 ∨ d = 2) (hc : c ≤ 2*L) :
    Cap (packetCap orders id N d (tables N c).kernel (CyclicRow.build N d)) (58*L) := by
  have hl := h.room
  have hw : Cap (mag (Center.choose (tables N c).kernel.weights d)) (12*L) := by
    simp only [tables,Center.init,Center.constants,Center.setupEq]
    exact (magnitude (seeds h hd c)).enlarge (by omega)
  have he := h.division hw
  have ht : Cap 3 2 := by unfold Cap; decide
  have hv := ((ht.times (h.idx.plus capOne)).times (stored h hd false)).plus
    ((ht.times h.root).times (stored h hd true))
  have hs : Cap ((Center.size N (denominator N)*1)^d) (6*L) := by
    rw [mul_one]
    rcases hd with rfl|rfl
    · rw [pow_one]; exact h.center.enlarge (by omega)
    · rw [sq]; exact (h.center.times h.center).enlarge (by omega)
  have hu := (ht.times ((ht.times (hs.plus capOne)).times capOne)).times hv
  exact ((hu.plus (he.plus he)).plus hu).enlarge (by omega)

theorem digitsBound (h : Data N L) (hc : c ≤ 2*L) : digits N c ≤ 61*L := by
  have hl := h.room
  have hr : Cap (rotateCap orders id N (tables N c)) (58*L) :=
    max_le (packetBudget h (d:=2) (.inr rfl) hc) (packetBudget h (d:=1) (.inl rfl) hc)
  exact (Nat.add_le_add_left hr.extraBound c).trans (by omega)
