import FastRadialBank
namespace Rectangles.Analysis.Digits.Fast.RadialNode
open Line Line.Fixed Safe Far Level Transfer Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
open NodeEval Direct _root_.Rectangles.Analysis.Tree
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k : ℕ} {w p : Bool}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Direct.sources
  LeafBank.material Box.model Regular.samples

variable {x : ℤ}
def within (N : ℕ) : Level.Job → Prop
  | .one j => j ≤ N.sqrt
  | _ => True

theorem fromTips {S : Finset ℕ} {u : Tips} (hc : captures S l u)
    (hp : ∀ i ∈ S, i ≤ N.sqrt) (x y : ℤ) : within N (job x y (translate l u)) := by
  cases u with
  | empty | many => trivial
  | one j =>
    change S = {l+j} at hc
    exact hp _ (by rw [hc]; exact mem_singleton_self _ : l+j ∈ S)

theorem fromZero {S : Finset ℕ} {u : Tips} (hc : captures S 0 u)
    (hp : ∀ i ∈ S, i ≤ N.sqrt) (x y : ℤ) : within N (job x y u) := by
  have he : translate 0 u = u := by cases u <;> simp [translate]
  simpa only [he] using fromTips hc hp x y

theorem withinFocus (hn : 2^32 ≤ N) (hm : 0 < m) (hb : baseScale N ≤ m)
    (ht : m ≤ ceilingScale N) (hl : l ≤ r) (hr : r ≤ N.sqrt)
    (hw : r-l ≤ 2*Line.rad N*m) (hd : 0 < d)
    (hc : Nodal.closeTo N s m ((x:ℝ)/d)) :
    within N (dispatch N s m (packNear Build.Q Build.D
      (Level.fetch N (Box.model N) x d (Level.prepare N (Box.model N) s m l r))).data) := by
  classical
  have hk := ht.trans (Line.capBound N)
  have hN : 2 ≤ N := by omega
  unfold Level.prepare
  dsimp only
  by_cases hf : Strip.flat (Strip.chart N s m l r) = true
  · rw [ite_eq_left hf,Level.fetch]
    have hp : ∀ i ∈ rest N s m l r, i ≤ N.sqrt := by
      intro i hi
      exact (mem_Ioc.mp (memRest.mp hi).1).2.trans hr
    exact fromZero (Strip.tipsSpec hm hk hw hf) hp _ _
  · have hh := mt (Strip.flatEq hm hk s l r).mpr hf
    have he := suitableBox (suitableFrom (readyFrom hn) hb) hr hw hh
    have ho := Nodal.orientFits (Nodal.tileFits hc hN hr hm hk he)
    have hq := Box.runEq hd hc hN hm ht (hl.trans hr) he
    have hu := directEq hd hc hN hm ht (hl.trans hr) he
    rw [ite_eq_right hf,fetchBox]
    dsimp only
    unfold Box.region at hu hq
    rw [hu,Box.orientEq N x hd,Strip.chartEq hm hk]
    rw [Box.orientEq N x hd,Strip.chartEq hm hk] at hq
    have hv := Box.excluded ho hq
    have hp : ∀ i ∈ Nodal.residualIndices N ((x:ℝ)/d)
        (Nodal.orientZ N ((x:ℝ)/d) (tileChart N s m l r)), i ≤ N.sqrt := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (ho.inside j (mem_filter.mp hj).1).2.1
    simp only [packNear,dispatch,onGrid,(cornersEq _ _ _).1]
    exact fromZero hv hp _ _


theorem loadedRange {q : Line.Job} (hn : 2^32 ≤ N) (hm : 0 < m) (hv : Nodal.valid N m q)
    (t : ℕ) (j : Fin 94) (w : Bool) :
    let a := Transfer.node N t m j
    let u := loadAt (Direct.sources N) N t w a.1 a.2 q
    0 < a.2 ∧ within N (pickJob N t a.1 a.2 u) := by
  classical
  intro a u
  have hs := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hd : 0 < a.2 := by simp only [a,Transfer.node]; positivity
  refine ⟨hd,?_⟩
  unfold u
  cases q with
  | whole l r =>
    obtain ⟨hl,hr,hw⟩ := hv
    have he : (if w then (Direct.sources N).leaves.2 else (Direct.sources N).leaves.1) = LeafBank.material N w := by
      unfold Direct.sources
      cases w <;> rfl
    have hu : Short.fetchZ N (LeafBank.material N w) a.1 a.2 l =
        Fixed.fetch N (LeafBank.material N w) (Nodal.leafKey N ((a.1:ℝ)/a.2) l) := by
      have hh := Short.keyEq N a.1 hd l
      rw [Int.cast_natCast] at hh
      rw [← hh]
      rfl
    rw [loadAt,he,hu]
    let k := Nodal.leafKey N ((a.1:ℝ)/a.2) l
    rw [pickJob,LeafBank.fetchEq hn (hl.trans hr),LeafPath.savedTips,tipsTable,
      scanEq Tips.empty (tipsStepAt N k) (tipsAt N k) rfl (fun _ => rfl) hw]
    apply fromTips (Nodal.captureAll N ((a.1:ℝ)/a.2) l (r-l))
    intro i hi
    exact (mem_Ioc.mp (mem_filter.mp hi).1).2.trans (by omega)
  | focused k l r =>
    obtain ⟨hb,ht,hk,hl,hr,hw⟩ := hv
    have hp : 0 < k := lt_of_lt_of_le (by unfold baseScale Line.rad; positivity) hb
    have hi : Nodal.closeTo N t k (((a.1:ℤ):ℝ)/a.2) := by
      rw [Int.cast_natCast,show (a.1:ℝ)/a.2 = nodeAngle N t m j from Transfer.nodeEq _ _ _ _]
      exact Nodal.nodeClose (by omega) hp hm hk t j
    have h := withinFocus hn hp hb ht hl hr hw hd hi
    rw [Direct.packets]
    generalize (packNear _ _ _).data = v at h ⊢
    cases v with
    | flat => exact h
    | box _ _ z => cases z <;> exact h
