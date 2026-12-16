import FastTapeStatic
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape

open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ circuit threshold
set_option maxHeartbeats 3200000
theorem testOK {z : ℂ} {t : ℕ} (ht : t < n) (ha : a ≤ precision N)
    (hi : i ≤ 514*Short.radius N) (hj : j ≤ 514*Short.radius N) (hk : k ≤ N.sqrt)
    (hz : Rep n (denom N) (coord n N a i j k t) z)
    (hw : 22*Width.limit n N+1800 ≤ w) (s : Bank w) (M : Mem w)
    (hM : Loaded M 33 (tape n N a i j k t)) :
    ∃ r L, Run circuit s M r L ∧ Keeps M L 32 ∧ ((r 5).val = 1 ↔ 1/4 ≤ ‖z‖) := by
  have hn := Nat.zero_lt_of_lt ht
  have hp := thresholdOK ht ha hi hj hk
  have hs := Width.scaleLo n N
  have hR := Width.limitLo (n:=n) (N:=N) (e:=50*Width.scale n N) (by omega)
  have eq : (threshold n N a i j k t).code =
      sub (mul (num 16) (mag (coord n N a i j k t))) (num (denom N ^ 2)) := by
    simp only [threshold,normF,realF,imagF,cosF,sinF,integer,plus,times,diff,flip,lit,unit,rot,joinForm,coord,intCode,cosine,sine,mag,sq,sub]
  have he : CyclicRow.Exact n (threshold n N a i j k t).code
      (16*((‖z‖*(denom N:ℝ))^2) - ((denom N^2:ℕ):ℝ)) := by
    have hh := ((natural n 16).times hz.magEq).minus (natural n (denom N^2))
    rw [Nat.cast_ofNat] at hh
    rw [eq]
    exact hh
  obtain ⟨r,L,hr,hl,hb⟩ := signSpec hp he hn hR hw (levelOK _ _ _ _ _ _ _) (by decide : 32 < 33) s M hM
  rw [uniform] at hr
  refine ⟨r,L,hr,hl,?_⟩
  rw [hb,← keepEq hn (denomPos N) hz]
  rw [eq]
  change (keep n (denom N) (coord n N a i j k t)).toNat = 1 ↔ _
  cases keep n (denom N) (coord n N a i j k t) <;> decide

