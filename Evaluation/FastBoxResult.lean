import FastBoxQuery
namespace Rectangles.Analysis.Digits.Fast.Box
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N m s l r : ℕ} {C : ChartZ}

open Build
variable {x : ℤ}

def region (N s m l r : ℕ) (x : ℤ) (d : ℕ) :=
  orient N x d (Strip.chart N s m l r)

def run (N : ℕ) (t : Store) (C : ChartZ) (x : ℤ) (d : ℕ) :=
  locate N t C.s (Nat.clog 2 C.s.A,Nat.clog 2 C.s.B) (key N x d C)

variable {d : ℕ}
theorem regionEq (hd : 0 < d) (hm : 0 < m) (ht : m ≤ ceilingScale N) (s l r : ℕ) (x : ℤ) :
    region N s m l r x d = Nodal.orientZ N ((x:ℝ)/d) (tileChart N s m l r) := by
  rw [region,orientEq N x hd,Strip.chartEq hm (ht.trans (Line.capBound N))]

theorem runEq (hd : 0 < d) (hcl : Nodal.closeTo N s m ((x:ℝ)/d)) (hN : 2 ≤ N)
    (hm : 0 < m) (ht : m ≤ ceilingScale N) (hl : l ≤ N.sqrt) (he : enabled N s m l r) :
    let C := region N s m l r x d
    decode N (run N (model N) C x d) =
      (Nodal.prepare C.s,concrete Q D (growthR N) C.s (Nodal.frameChart N ((x:ℝ)/d) C)) := by
  rw [regionEq hd hm ht]
  intro C
  obtain ⟨z,hz,_,_,ha,hb,_⟩ := Nodal.allAddresses hcl hN hm ht hl he
  change C.s.A = _ at ha
  change C.s.B = _ at hb
  have ha' : (Nat.clog 2 C.s.A,Nat.clog 2 C.s.B) = z := by
    rw [ha,hb,Nat.clog_pow _ _ (by decide),Nat.clog_pow _ _ (by decide)]
  obtain ⟨hu,hv⟩ := Nodal.chartRange hcl hN hm ht hl he
  have hk : Nodal.digitsZ N ((x:ℝ)/d) C ∈ keysZ N globalCap :=
    Finset.mem_product.mpr ⟨digitMem hu,digitMem hv⟩
  rw [run,ha',keyEq N x hd,locateEq hz ha hb hk]
  simp only [frame,Nodal.frameChart,boxFrame,roundFrame,Nodal.digitsZ,ha,hb]

theorem excluded {u : ℝ} (hc : Nodal.Fits N u C) {q : Nodal.Address × Block}
    (hq : decode N q =
      (Nodal.prepare C.s,concrete Q D (growthR N) C.s (Nodal.frameChart N u C))) :
    Line.captures (Nodal.residualIndices N u C) 0 (residual C q.1 q.2) := by
  let F := Nodal.frameChart N u C
  have he : Nodal.reservedRead C q.1 q.2.ranks q.2.reserved = Nodal.rankTips C F := by
    change Nodal.reservedRead C (decode N q).1 (decode N q).2.ranks (decode N q).2.reserved = _
    rw [hq]
    exact slotTips C F (fields Q D (growthR N) F)
  rw [residualEq,he,Nodal.rankTipsEq]
  exact Nodal.boxSpec hc F

end Rectangles.Analysis.Digits.Fast.Box
