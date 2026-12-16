import FastEvalReplay
namespace Rectangles.Analysis.Digits.Fast.NodeEval
open Line Line.Fixed Safe Far Level Transfer Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k : ℕ} {w p : Bool}


open Direct _root_.Rectangles.Analysis.Tree
attribute [local irreducible] Direct.sources LeafBank.material Box.model

def pickJob (N t s m : ℕ) : Payload → Level.Job
  | .whole l n u => job s m (translate l (u.tips.getD n Tips.empty))
  | .focused k (.flat v) => inCell N t k v
  | .focused _ (.box _ _ v) => job s m v

def fits (N t s m : ℕ) (u : Payload) : Prop :=
  proper (pickJob N t s m u) ∧ (match u with
    | .focused k _ => 0 < k ∧ k ≤ 2*N.sqrt
    | _ => True)

theorem loadedFits {q : Line.Job} (hn : 2^32 ≤ N) (hm : 0 < m) (hv : Nodal.valid N m q)
    (t : ℕ) (j : Fin 94) (w : Bool) :
    let a := Transfer.node N t m j
    let u := loadAt (Direct.sources N) N t w a.1 a.2 q
    0 < a.2 ∧ fits N t a.1 a.2 u := by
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
    refine ⟨?_,trivial⟩
    let k := Nodal.leafKey N ((a.1:ℝ)/a.2) l
    rw [pickJob,LeafBank.fetchEq hn (hl.trans hr),LeafPath.savedTips,tipsTable,
      scanEq Tips.empty (tipsStepAt N k) (tipsAt N k) rfl (fun _ => rfl) hw]
    apply fromCapture (Nodal.captureAll N ((a.1:ℝ)/a.2) l (r-l))
    intro i hi
    exact lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_filter.mp hi).1).1
  | focused k l r =>
    obtain ⟨hb,ht,hk,hl,hr,hw⟩ := hv
    have hp : 0 < k := lt_of_lt_of_le (by unfold baseScale Line.rad; positivity) hb
    have hi : Nodal.closeTo N t k (((a.1:ℤ):ℝ)/a.2) := by
      rw [Int.cast_natCast,show (a.1:ℝ)/a.2 = nodeAngle N t m j from Transfer.nodeEq _ _ _ _]
      exact Nodal.nodeClose (by omega) hp hm hk t j
    have h := focusProper hn hp hb ht hl hr hw hd hi
    rw [packets]
    refine ⟨?_,hp,ht.trans (Line.capBound N)⟩
    generalize (packNear _ _ _).data = v at h ⊢
    cases v with
    | flat => exact h
    | box _ _ z => cases z <;> exact h

