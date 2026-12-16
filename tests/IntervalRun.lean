import T06Solution
import FastSignalIntervals

/- The query contract and the stronger, sample-specific allowance are
   different estimates on the actual values read from the machine.
   No alteration of the T06 target or of its two compiled fragments. -/
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w a c K L C D N y l r : ℕ}

namespace Cells.Service.Interface
open Line Line.Fixed RegularCount Tensor World World.Directory Setup Setup.SeriesWork
attribute [local irreducible] Directory.words Relocate.limit Calc.answer RadialNode.prepare
variable {u v : Fragment}

/-- For the exact memory returned by a query, distinguish the fixed initial range
    from the range using the computed tables. -/
def detail (L N y l r : ℕ) (st : State w) : Prop :=
  ∀ i j : Bool,
    let pos := T06.offset i j
    let x := T06.value st pos
    (N < L → x = 0 ∧ (st.mem (pos+4)).val = 1) ∧
    (L ≤ N → x = Series.val (Direct.query (RadialNode.prepare N) y l r i j) ∧
       ‖x - T06.sum N y l r i j‖ ≤ Signal.allowance N y)

theorem precise (hw : 0 < w) (hn : 2^32 ≤ N) (hs : y < grid N) (h₁ : 1 ≤ l)
    (h₂ : r ≤ N.sqrt) (hl : L ≤ N) {st : State w}
    (ho : Calc.written N y l r st.mem) : detail L N y l r st := by
  intro i j
  obtain ⟨hd,he⟩ := Signal.intervalError hn hs h₁ h₂ i j
  have hp : 0 < (Calc.answer N y l r i j).den := by unfold Calc.answer; exact hd
  have hv := (Calc.five (st := st) hw (Calc.block ho i j) hp).2
  unfold Calc.answer at hv
  rw [Safe.sums,Tree.exactInterval _ _ h₁] at he
  refine ⟨fun h => False.elim ((not_lt.mpr hl) h),fun _ => ⟨hv,?_⟩⟩
  rw [hv]
  exact he

theorem finite (hw : 0 < w) (hl : N < L) {st : State w}
    (h : Invariant K L N st.mem) : detail L N y l r st := by
  rw [Invariant,ite_eq_right (not_le.mpr hl)] at h
  intro i j
  refine ⟨fun _ => ⟨ShortRange.value h i j,?_⟩,fun e => False.elim ((not_lt.mpr e) hl)⟩
  rw [h,ShortRange.denominator,wrapEq,Nat.cast_one,oneVal hw]

theorem reply (h : Engine u v K L C D) (p : Room u v K L a c N)
    (hc : C ≤ c) (st : State (a*precision N)) (ht : Invariant K L N st.mem)
    (hy : y < grid N) (hi : 1 ≤ l) (hj : l ≤ N.sqrt+1) (hr : r ≤ N.sqrt) :
    ∃ (out : State (a*precision N)) (t b : ℕ),
      Runs (ask L v a c).program (K*N) (T06.request st N y l r) out t b ∧
      t ≤ total K L u v a c ∧ b ≤ 6*(a*precision N)*t ∧
      T06.accurate (total K L u v a c) N y l r out ∧
      detail L N y l r out ∧ Invariant K L N out.mem := by
  by_cases hl : L ≤ N
  · let x : Directory.Args D :=
      ⟨N,y,l,r,p.size.large,hy,hi,hj,hr,h.bound _ p.size.large⟩
    rw [Invariant,ite_eq_left hl] at ht
    obtain ⟨s,T,k,hk,hb,ho,hv,_⟩ := h.query x hl st hc p.size ht
    have hn : (Directory.initial st x 0).val = N := valNat p.n
    have t := Choose.large (u := ShortRange.query) hn p.threshold p.size.positiveWidth hl rfl rfl hk
    obtain ⟨b,hb',hc'⟩ := t.finish ((by decide : 0 < 20).trans_le p.low) p.size.positiveWidth
    refine ⟨_,_,_,hb',?_,hc',?_,?_,?_⟩
    · apply le_trans _ askTime
      exact (Nat.succ_le_succ (Nat.add_le_add_left hb _)).trans (Nat.le_succ _)
    · exact accurateUp (ho.accurate p.size.positiveWidth p.size.large hy hi hr)
        ((by omega : 1 ≤ K+9).trans limits.1)
    · exact precise p.size.positiveWidth p.size.large hy hi hr hl ho
    · rw [Invariant,ite_eq_left hl]
      exact hv
  · obtain ⟨o,k,b,hk,htime,hb,ha,hv,_⟩ := h.read p hc st ht hy hi hj hr
    exact ⟨o,k,b,hk,htime.trans askTime,hb,ha,
      finite p.size.positiveWidth (lt_of_not_ge hl) hv,hv⟩

/-- The state invariant is established once, then restored after every query.
    Step and bit bounds use the same prep and query traces. -/
def detailed (first read : Program) (B L N w : ℕ) : Prop :=
  ∃ (m k b : ℕ) (start : State w) (ok : Mem w → Prop),
    Fits first N w m ∧ Fits read N w m ∧ 20 ≤ m ∧ m + 9 ≤ B*(N+1) ∧
    grid N ≤ 2^w ∧
    Runs first m (init w N) start k b ∧ k ≤ B*(N+1)*precision N ∧
    b ≤ 6*w*k ∧ ok start.mem ∧
    ∀ (st : State w), ok st.mem → ∀ s l r : ℕ,
      s < grid N → 1 ≤ l → l ≤ N.sqrt+1 → r ≤ N.sqrt →
      ∃ (last : State w) (t cost : ℕ),
        Runs read m (T06.request st N s l r) last t cost ∧ t ≤ B ∧ cost ≤ 6*w*t ∧
        T06.accurate B N s l r last ∧ detail L N s l r last ∧ ok last.mem

theorem service (h : Engine u v K L C D) (p : Room u v K L a c N)
    (hc : C ≤ c) :
    detailed (setup L u a c).program (ask L v a c).program
      (total K L u v a c) L N (a*precision N) := by
  obtain ⟨s,T,k,hk,hb,ho⟩ := h.start p hc
  obtain ⟨b,hb',hc'⟩ := hk.finish ((by decide : 0 < 20).trans_le p.low) p.size.positiveWidth
  refine ⟨K*N,_,_,_,Invariant K L N,p.setup,p.ask,p.low,
    wordBudget.trans (Nat.mul_le_mul_right _ limits.1),p.grid,hb',?_,hc',ho,?_⟩
  · exact hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ limits.2.1))
  · intro st hst y l r hy hi hj hr
    exact reply h p hc st hst hy hi hj hr

/-- One pair of finite programs gives the original T06 guarantee for every N
    in its domain and the stronger estimates at and above a fixed cutoff. -/
theorem certified :
    ∃ (prep read : Program) (a C L : ℕ), 0 < a ∧ 0 < C ∧
      ∀ N, 2^32 ≤ N →
        T06.service prep read C N (a*precision N) ∧
        detailed prep read C L N (a*precision N) := by
  obtain ⟨u,v,K,L,C,D,h⟩ := engine
  obtain ⟨B,hb⟩ := chooseWidth u v K L (C+1)
  have g := hb B le_rfl
  have hd := g.width
  refine ⟨(setup L u B (C+1)).program,(ask L v B (C+1)).program,B,
    total K L u v B (C+1),L,by omega,lt_of_lt_of_le (by omega : 0 < K+9) limits.1,?_⟩
  intro N hn
  have p := h.available g (Nat.succ_pos _) hn
  exact ⟨h.service p (Nat.le_succ C),service h p (Nat.le_succ C)⟩

#print axioms certified

end Cells.Service.Interface
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
