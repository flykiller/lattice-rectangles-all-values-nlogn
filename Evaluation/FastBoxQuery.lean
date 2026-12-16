import FastIndexSearch
import FastBoxStore
namespace Rectangles.Analysis.Digits.Fast.Box
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N m s l r : ℕ} {C : ChartZ}

open Build

noncomputable def decode (N : ℕ) (q : Nodal.Address × Block) :=
  (q.1,restore (Words.boxBits N) q.2)

theorem locateEq {s : SliceZ} {z : Shape} {k : Key}
    (hz : z ∈ shapeCodes N) (ha : s.A = 2^z.1) (hb : s.B = 2^z.2) (hk : k ∈ keysZ N globalCap) :
    decode N (locate N (model N) s z k) =
      (Nodal.prepare s,concrete Q D (growthR N) s (frame N z k)) := by
  have ho := codeMem s.A s.B s.a s.b
  unfold locate
  rw [pageEq hz]
  dsimp only
  rw [getKeysEq _ hk,← ha,← hb,codeEq,fetchEq _ ho]
  let c := orderCode s.A s.B s.a s.b
  have hh : restore (Words.boxBits N) (rawBlock N z k c) =
      concrete Q D (growthR N) s (frame N z k) := by
    rw [restoreEq,Words.dataSlotEq hz hk,← ha,← hb]
    rfl
  have he := congrArg Slot.order hh
  change (rawBlock N z k c).order = _ at he
  simp only [decode,boundsEq,show orderCode s.A s.B s.a s.b = c from rfl,hh,he]
  simp only [concrete,slotEq,Build.ranks,Nodal.prepare,c]

end Rectangles.Analysis.Digits.Fast.Box
