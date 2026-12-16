import FastBlockCore
import SampleSpace
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N t m k l r : ℕ}

def prepare (s : SliceZ) : Address :=
  let c := orderCode s.A s.B s.a s.b
  let T := (permZ s.A s.B c).toArray
  let rank := fun e => binaryRank (fun i => projZ s.a s.b i ≤ e) T
  ⟨c,rank s.l,rank s.r⟩

def reservedRead (C : ChartZ) (h : Address) (counts : Array ℕ) (rows : Array VecZ) :=
  window (counts.getD h.first 0) (counts.getD h.stop 0)
    (fun k => idx C (rows.getD k (0,0)))

theorem preparedTips (C : ChartZ) (F : FrameZ) :
    let h := prepare C.s
    rankTips C F = reservedRead C h
      (counts (mark F) (permZ C.s.A C.s.B h.code)).toArray
      (reservedList C.s.A C.s.B h.code F).toArray := by rfl

def cachedInterval (h : Address) (T : Array ℂ) := T.getD h.stop 0 - T.getD h.first 0

theorem preparedInterval (s : SliceZ) (g : FieldZ) :
    let h := prepare s
    intervalRead s.A s.B g s.a s.b s.l s.r =
      cachedInterval h (columnZ s.A s.B g h.code) := by rfl

def depthOf (s : SliceZ) :=
  Nat.clog 2 ((sortedByZ (directions s.A s.B) tilt).toArray.size+1) +
  2*Nat.clog 2 ((permZ s.A s.B (prepare s).code).toArray.size+1)

-- The new coefficient 512 in baseScale leaves less slack. Use K² ≤ N
-- before passing to the logarithm, both here and in Build.sizeDepth.
theorem directionBudget (hn : 2^32 ≤ N) {c : ℕ} (hc : c ≤ 192*rad N^2) :
    3*c ≤ N := by
  have ht := (scaleFacts hn).1
  unfold baseScale at ht
  have hk : 3 ≤ N.sqrt := by by_contra! h; rw [Nat.sqrt_lt] at h; omega
  have hs : 3*N.sqrt ≤ N :=
    (Nat.mul_le_mul_right _ hk).trans (Nat.sqrt_le N)
  omega

theorem depthBound (hn : 2^32 ≤ N) (s : SliceZ)
    (hh : (gridBox s.A s.B).card ≤ 192*rad N^2) : depthOf s ≤ 3*precision N := by
  obtain ⟨h1,h2⟩ := tableDepth s.A s.B
  have ht := directionBudget hn hh
  have h3 : 3*(gridBox s.A s.B).card+1 ≤ N+2 := by omega
  have h4 : (gridBox s.A s.B).card+1 ≤ N+2 := by omega
  have h5 := h1.trans (Nat.clog_mono_right 2 h3)
  have h6 := Nat.clog_mono_right 2 h4
  rw [depthOf,h2]
  unfold precision
  omega

def setupFuel (N t : ℕ) (x : ℝ) : Job → ℕ
  | .whole _ _ => 0
  | .focused k l r =>
    3*(precision N+5) + if flatTile N t k l r then 0 else
      depthOf (orientZ N x (tileChart N t k l r)).s

theorem setupBound (hn : 2^32 ≤ N) {q : Job} (hv : valid N m q)
    (t : ℕ) (x : ℝ) : setupFuel N t x q ≤ 6*precision N+15 := by
  cases q with
  | whole => simp [setupFuel]
  | focused k l r =>
    obtain ⟨hk,ht,_,_,hr,hd⟩ := hv
    rw [setupFuel]
    split
    · omega
    · rename_i h
      have he := suitableBox (suitableFrom (readyFrom hn) hk) hr hd h
      have hp : 0 < k := lt_of_lt_of_le (by unfold baseScale rad; positivity) hk
      obtain ⟨z,hz,h1,h2⟩ := orientShape (u:=x) hp (ht.trans (capBound N)) he
      have hb := (mem_filter.mp hz).2
      rw [← h1,← h2] at hb
      have := depthBound hn _ hb
      omega

def vectorFuel (N t m : ℕ) (q : Job) :=
  ∑ j : Fin 94, setupFuel N t (nodeAngle N t m j) q

theorem vectorBound (hn : 2^32 ≤ N) {q : Job} (hv : valid N m q)
    (t : ℕ) : vectorFuel N t m q ≤ 94*(6*precision N+15) := by
  refine (sum_le_sum (s:=univ) (fun j _ => setupBound hn hv t (nodeAngle N t m j))).trans_eq ?_
  simp

end Rectangles.Analysis.Line.Nodal
namespace Rectangles.Analysis.Line.Indexed
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree Geometry
open scoped Classical
variable {N n : ℕ}
theorem result (hn : 2^32 ≤ N) (h : n ≤ N) :
    count N n = ((rectangles n).card : ℤ) ∧
    nodeBits N+1 ≤ 19*precision N+117+matrixBits ∧
    readerJobs (Nodal.tableReader N) N ≤ 18944000*N ∧
    (∀ q : Fin (readerJobs (Nodal.tableReader N) N) → ℕ × ℕ × Job,
     (∀ i, Nodal.valid N (q i).2.1 (q i).2.2) →
     ∑ i, Nodal.vectorFuel N (q i).1 (q i).2.1 (q i).2.2 ≤ 18944000*N*(94*(6*precision N+15))) := by
  have hj := (readerJobsEq (Nodal.tableReader N) N).le.trans (jobSharp hn)
  refine ⟨countCorrect h,by have := nodeLinear (by omega : 2 ≤ N); omega,hj,?_⟩
  intro q hq
  refine (sum_le_sum (s:=univ) (fun i _ => Nodal.vectorBound hn (hq i) (q i).1)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hj
end Rectangles.Analysis.Line.Indexed
