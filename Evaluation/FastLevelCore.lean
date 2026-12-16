import FastLevelOrder
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
open Series (Counted)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j : ℕ} {w p : Bool}

open Finset _root_.Rectangles.Analysis.Tree
noncomputable def bulk (N s : ℕ) (w p : Bool) : NearPacket → ℂ
  | .flat _ => 0
  | .box c a _ =>
    let u := Line.angle N s
    jointSum (Words.boxBits N) a (weightZ N c p) w (growthR N)
      (diffZ N (Nodal.offZ N u c)) (diffZ N (Nodal.slZ N u c)) (Nodal.scaleZ N u c)

noncomputable def core (N s k : ℕ) (w p : Bool) : Option SmallPart → ℂ
  | none => 0
  | some z => unpack k z.value / (Short.modulus N:ℂ)^94 + bulk N s w p z.near

theorem coreEq (hn : 2^32 ≤ N) (hd : 0 < d) (ht : d ≤ (balanced N).top)
    (s k : ℕ) (w p : Bool) (z : Option SmallPart) :
    core N s k w p z + target N s w p (partJob N s d z) = smallValue N s d k w p z := by
  have hm : 0 < localSize N d := hd.trans_le (le_max_right _ _)
  have hk : localSize N d ≤ 2*N.sqrt := (scaleCap hn ht).trans (Line.capBound N)
  have he : localSize N d = localScale N d := rfl
  cases z with
  | none => exact zero_add _
  | some v =>
    cases v with
    | mk x a =>
      cases a with
      | flat t =>
        simp only [core,bulk,target,partJob,dispatch,inCellEq hm hk,smallValue,packetValue,add_zero,← he]
      | box c a t =>
        simp only [core,bulk,target,partJob,dispatch,onGridEq,smallValue,packetValue,add_assoc]

noncomputable def leafCore (N s e : ℕ) (p : Bool) (v : Slice) : ℂ :=
  let l := floorBlock (width N 2) e
  let u := Line.angle N s
  ∑ d ∈ range Nodal.orders, ∑ j ∈ range (d+1),
    blend (displace N (Nodal.leafA N u l)) (displace N (Nodal.leafB N u)) d j *
      Short.decode N l p (item v d j)

theorem leafCoreEq (N s e : ℕ) (w p : Bool) (v : Slice) :
    leafCore N s e p v + target N s w p (leafJob N s e v) = leafResult N s e w p v := by
  rw [add_comm,leafJob,target,onGridEq,leafResult]
  cases v with
  | mk t a => cases t <;> rfl

end Rectangles.Analysis.Digits.Fast.Level
