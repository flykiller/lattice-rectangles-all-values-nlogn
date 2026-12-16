import FastReaderTypes
import FastSliceCore
import FixedTransform
noncomputable section
namespace Rectangles.Analysis.Line.Fixed
open Safe Far Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N B n l m : ℕ}

def write (N : ℕ) (k : LeafKey) (w p : Bool) (d j : ℕ) :=
  accumulate (keepBits N) (leafM N) (cell N k w p d j)

def putLeaf (N : ℕ) (w : Bool) (k : LeafKey) : Leaf :=
  ⟨(Build.fill Tips.empty (tipsStepAt N k) (leafM N)).out,
   Array.ofFn fun d : Fin Nodal.orders =>
     Array.ofFn fun j : Fin (d.val+1) =>
       ((write N k w false d j).out,(write N k w true d j).out)⟩

def putAll (N : ℕ) (w : Bool) : Cache :=
  axisStore (8193*rad N^3) fun a =>
  axisStore 16385 fun b =>
  axisStore (16385*rad N^5) fun c =>
  putLeaf N w ((a,b),(c,(leafDigit N (Line.leafB N 0)).2))

def fetch (N : ℕ) (T : Cache) (k : LeafKey) : Leaf :=
  let U := axisRead (8193*rad N^3) T #[] k.1.1
  let V := axisRead 16385 U #[] k.1.2
  axisRead (16385*rad N^5) V ⟨#[],#[]⟩ k.2.1

theorem fetchEq (hn : 2^32 ≤ N) (hl : l ≤ N.sqrt) (s : ℝ) (w : Bool) :
    fetch N (putAll N w) (Nodal.leafKey N s l) = putLeaf N w (Nodal.leafKey N s l) := by
  have h := Nodal.leafKeyFits hn hl s
  simp only [leafKeys,mem_product,mem_singleton] at h
  simp only [fetch,putAll,axisExact _ _ h.1.1,axisExact _ _ h.1.2,axisExact _ _ h.2.1,← h.2.2]

def work (N : ℕ) (w : Bool) :=
  ∑ k ∈ leafKeys N, ((Build.fill Tips.empty (tipsStepAt N k) (leafM N)).cost +
    ∑ d ∈ range Nodal.orders, ∑ j ∈ range (d+1),
     ((write N k w false d j).cost + (write N k w true d j).cost))

theorem workBound (hn : 2 ≤ N) (w : Bool) :
    work N w ≤ keyConstant*Nodal.leafColumns*3*2048*N := by
  refine le_trans ?_ (Nodal.leafSpaceBound hn w)
  simp only [work,write,accCost,(Build.fillSpec _ _ _).2,Nodal.leafEntries,
    tipsTable,Nodal.leafColumn,scanSize,le_refl]

theorem pairEq (N : ℕ) (w : Bool) (k : LeafKey) {d j : ℕ}
    (hd : d < Nodal.orders) (hj : j < d+1) :
    fetchPair (putLeaf N w k) d j =
      ((write N k w false d j).out,(write N k w true d j).out) := by
  unfold fetchPair putLeaf
  dsimp only
  rw [tabGet _ _ hd]
  dsimp only
  rw [tabGet _ _ hj]

def loadPair (N n : ℕ) (p : Bool) (l : ℕ) (T : Pair) :=
  wt N p l * unpack (keepBits N) (T.1.getD n 0) +
    (if p then 1/(N.sqrt:ℂ) else 0)*unpack (keepBits N) (T.2.getD n 0)

def reference (N n : ℕ) (w p : Bool) (l : ℕ) (k : LeafKey) (d j : ℕ) :=
  wt N p l * (Nodal.leafColumn N k w false d j).getD n 0 +
    (if p then 1/(N.sqrt:ℂ) else 0)*(Nodal.leafColumn N k w true d j).getD n 0

theorem termError (hN : 2^32 ≤ N) {i d : ℕ} (hi : i ≤ leafM N)
    (w p : Bool) (k : LeafKey) (hd : d < Nodal.orders) (j : ℕ) :
    ‖unpack (keepBits N) (encode (keepBits N) (cell N k w p d j i)) -
      Nodal.leafCell N k w p d j i‖ ≤ stepSize (leafBits N) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cell N k w p d j i) _).trans
    ((add_le_add (encodeBound _ _) (cellError hN hi k w p hd j)).trans_eq ?_)
  rw [keepBits,stepSize,stepSize,pow_succ,mul_inv]
  ring

theorem writeError (hN : 2^32 ≤ N) (hn : n ≤ leafM N)
    (w p : Bool) (k : LeafKey) {d : ℕ} (hd : d < Nodal.orders) (j : ℕ) :
    ‖unpack (keepBits N) ((write N k w p d j).out.getD n 0) -
      ∑ i ∈ Ioc 0 n, Nodal.leafCell N k w p d j i‖ ≤ n * stepSize (leafBits N) := by
  rw [write,accExact _ _ hn,unpackSum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun i hi => termError hN ((mem_Ioc.mp hi).2.trans hn) w p k hd j)).trans_eq ?_)
  rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]

theorem pairError (hN : 2^32 ≤ N) (hn : n ≤ leafM N) (hl : l ≤ N.sqrt)
    (w p : Bool) (k : LeafKey) {d j : ℕ} (hd : d < Nodal.orders) (hj : j < d+1) :
    ‖loadPair N n p l (fetchPair (putLeaf N w k) d j) - reference N n w p l k d j‖ ≤
      2*leafM N*stepSize (leafBits N) := by
  have aux (q : Bool) (c : ℂ) (hc : ‖c‖ ≤ 1) :
      ‖c*unpack (keepBits N) ((write N k w q d j).out.getD n 0) -
        c*(Nodal.leafColumn N k w q d j).getD n 0‖ ≤ leafM N*stepSize (leafBits N) := by
    rw [← mul_sub,norm_mul,Nodal.leafColumnEq hn]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans
      ((writeError hN hn w q k hd j).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
        (by unfold stepSize; positivity)))
  rw [pairEq _ _ _ hd hj,loadPair,reference,add_sub_add_comm]
  exact (norm_add_le_of_le (aux false _ (wtBound N p hl)) (aux true _ (weightBound (by omega) p))).trans_eq
    (by ring)

def farValue (N : ℕ) (s : ℝ) (l n : ℕ) (p : Bool) (T : Leaf) :=
  let x := displace N (Nodal.leafA N s l)
  let y := displace N (Nodal.leafB N s)
  ∑ d ∈ range Nodal.orders, ∑ j ∈ range (d+1),
    blend x y d j * loadPair N n p l (fetchPair T d j)

set_option maxHeartbeats 600000 in
theorem farError (hN : 2^32 ≤ N) (hn : n ≤ leafM N) (hl : l ≤ N.sqrt) (s : ℝ) (w p : Bool) :
    ‖farValue N s l n p (putLeaf N w (Nodal.leafKey N s l)) -
      Nodal.leafSum N s l n w p‖ ≤ stepSize (nodeBits N+2) := by
  let k := Nodal.leafKey N s l
  let x := displace N (Nodal.leafA N s l)
  let y := displace N (Nodal.leafB N s)
  let E := 2*leafM N*stepSize (leafBits N)
  have he : 0 ≤ E := by unfold E stepSize; positivity
  have aux (d : ℕ) (hd : d ∈ range Nodal.orders) :
      ‖∑ j ∈ range (d+1), (blend x y d j *
       (loadPair N n p l (fetchPair (putLeaf N w k) d j) - reference N n w p l k d j))‖ ≤ E := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b:=∑ j ∈ range (d+1), ‖blend x y d j‖ * E) ?_ ?_
    · apply sum_le_sum
      intro j hj
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (pairError hN hn hl w p k (mem_range.mp hd)
        (mem_range.mp hj)) (norm_nonneg _)
    · rw [← sum_mul]
      exact mul_le_of_le_one_left he (mass _ _ (dispBound _ _) (dispBound _ _) _)
  have hh := (norm_sum_le _ _).trans (sum_le_sum aux)
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  simp only [mul_sub,sum_sub_distrib] at hh
  exact hh.trans (budget N)

def lookup (N : ℕ) (s : ℝ) (l n : ℕ) (w p : Bool) (T : Cache) :=
  let U := fetch N T (Nodal.leafKey N s l)
  (match U.tips.getD n Tips.empty with
  | .empty => 0
  | .one a => Nodal.targetRow N s w p (l+a)
  | .many a b c => Nodal.arrayRow N s w p (extract (Nodal.angle N s) (l+a) (l+b) (l+c))) +
  farValue N s l n p U

set_option maxRecDepth 8192 in
theorem leafError (hN : 2^32 ≤ N) (hn : n ≤ leafM N) (hr : l+n ≤ N.sqrt)
    (s : ℝ) (w p : Bool) :
    ‖lookup N s l n w p (putAll N w) - segment (Nodal.targetRow N s w p) l (l+n)‖ ≤
      stepSize (nodeBits N+2) + Nodal.tolerance N s := by
  have hl : l ≤ N.sqrt := by omega
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Nodal.leafRead N s l n w p) _).trans
    (add_le_add ?_ (Nodal.leafReadError hN hn hr s w p))
  have ht (k : LeafKey) : (putLeaf N w k).tips = tipsTable N k := (Build.fillSpec _ _ _).1
  simp only [lookup,fetchEq hN hl,ht,Nodal.leafRead]
  change ‖Nodal.leafNear N s l n w p + farValue N s l n p (putLeaf N w (Nodal.leafKey N s l)) -
    (Nodal.leafNear N s l n w p + Nodal.leafSum N s l n w p)‖ ≤ _
  rw [add_sub_add_left_eq_sub]
  exact farError (by omega) hn hl s w p
end Rectangles.Analysis.Line.Fixed
