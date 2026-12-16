import FastIndexCore
import FastReaderCore
import FastLevelBuild
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s m b k d D u j : ℕ} {w p : Bool}

open Build
variable {x : ℤ} {l r : ℕ}

def direct (N : ℕ) (T : Box.Store) (c : ChartZ) (h : Header) (key : Key) :=
  let t := Box.getKeys N (Box.page T h.shape).pages key
  (h.address,Box.fetch c.s.A t h.address.code)

theorem directEq (hd : 0 < d) (hc : Nodal.closeTo N s m ((x:ℝ)/d)) (hN : 2 ≤ N)
    (hm : 0 < m) (ht : m ≤ ceilingScale N) (hl : l ≤ N.sqrt) (he : enabled N s m l r) :
    let c := Box.region N s m l r x d
    let T := Box.model N
    direct N T c (header N T c) (Box.key N x d c) = Box.run N T c x d := by
  intro c T
  have hh := Box.runEq hd hc hN hm ht hl he
  have ha : (Box.run N T c x d).1 = Nodal.prepare c.s := congrArg Prod.fst hh
  have hb : (header N T c).address = Nodal.prepare c.s := by
    obtain ⟨z,hz,_,_,h1,h2,_⟩ := Nodal.allAddresses hc hN hm ht hl he
    have hu : c.s.A = 2^z.1 := by rw [show c = _ from Box.regionEq hd hm ht s l r x]; exact h1
    have hv : c.s.B = 2^z.2 := by rw [show c = _ from Box.regionEq hd hm ht s l r x]; exact h2
    have hk : ((0,0),(0,0)) ∈ keysZ N globalCap := by
      simp [keysZ,alphabetZ,axisZ]
      constructor <;> positivity
    simp only [header,hu,hv,Nat.clog_pow _ _ (by decide : 1 < 2),Prod.mk.eta]
    exact congrArg Prod.fst (Box.locateEq hz hu hv hk)
  unfold direct
  dsimp only
  rw [hb,← ha]
  rfl

end Rectangles.Analysis.Digits.Fast.Level
