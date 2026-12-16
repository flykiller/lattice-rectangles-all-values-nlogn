import FastDivisionTop

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m N b a i d L : ℕ} {s : Bank w} {M : Mem w}

theorem seedRange (hd : 0 < d) (hu : d < 2^L) (hw : L+b ≤ w) :
    let i := (seedIndex (d:Word w) (b:Word w) (Nat.log 2 d:Word w)).val
    radix b ≤ i ∧ i < 2*radix b := by
  intro i
  have ht := Nat.log_lt_of_lt_pow hd.ne' hu
  have hl : (2:ℤ)^Nat.log 2 d ≤ d := by exact_mod_cast Nat.pow_log_le_self 2 hd.ne'
  have hh : (d:ℤ) < 2*2^Nat.log 2 d := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
    rw [pow_succ'] at h
    exact_mod_cast h
  have he : (i:ℤ) = Division.index (2^b) (2^Nat.log 2 d) d := by
    have h := seedIndexEq (s:=b) (w:=w) (D:=(d:ℤ)) (L:=L) (t:=Nat.log 2 d)
      (by exact_mod_cast hd) (by exact_mod_cast hu) ht hw
    rw [Int.cast_natCast] at h
    exact h
  obtain ⟨hl',hh'⟩ := Division.slot (by positivity : 0 < (2:ℤ)^b) (by positivity) hl hh
  rw [← he] at hl' hh'
  unfold radix
  exact ⟨by exact_mod_cast hl',by exact_mod_cast hh'⟩

def seedAddr : Block :=
  .op .shl 3 0 6 ▷ .op .shr 3 3 2 ▷ .op .add 3 4 3 ▷ .op .add 0 6 2

def atSeed (s : Bank w) :=
  gate (gate (gate (gate s .shl 3 0 6) .shr 3 3 2) .add 3 4 3) .add 0 6 2

def readSeed : Code :=
  .cpu seedAddr ⋆ₘ .read 2 3 ⋆ₘ .cpu (.one 1 ▷ .op .shl 1 1 0)

def auxView (N : ℕ) (M : Mem w) : Mem w := fun i ↦ M (tableSpace N+i)

theorem readSeedSpec (hr : AuxRoom m N b w) (hs : Registers N b s) (M : Mem w)
    (hb : (s 4).val = tableSpace N) (hx : (seedIndex (s 0) (s 6) (s 2)).val < 2*radix b) :
    ∃ t, Run m readSeed s M t M 7 ∧ Registers N b t ∧ t 0 = alu .add (s 6) (s 2) ∧
      (t 2,t 1) = wordSeed (auxView N M) (s 0) (s 6) (s 2) := by
  obtain ⟨he,hj⟩ := hr.locate hb hx
  have hc : (atSeed s 3).val = tableSpace N + (seedIndex (s 0) (s 6) (s 2)).val := he
  let v := set (atSeed s) 2 (M (atSeed s 3).val)
  let t := gate (set v 1 (wrap w 1)) .shl 1 1 0
  have h1 : Run m (.cpu seedAddr) s M (atSeed s) M 4 :=
    .cpu (.seq (.op ..) (.seq (.op ..) (.seq (.op ..) (.op ..))))
  have h2 : Run m (.read 2 3) (atSeed s) M v M 1 := .read _ _ _ _ (hc.trans_lt hj)
  have h3 : Run m (.cpu (.one 1 ▷ .op .shl 1 1 0)) v M t M 2 :=
    .cpu (.seq (.one ..) (.op ..))
  refine ⟨t,.seq h1 (.seq h2 h3),⟨hs.shift,hs.mask,hs.base⟩,rfl,?_⟩
  apply Prod.ext
  · change M (atSeed s 3).val = _
    rw [hc]
    rfl
  · change alu .shl (wrap w 1) (alu .add (s 6) (s 2)) = _
    rw [wrapEq,Nat.cast_one]
    rfl

def divisionStart (i : ℕ) : Code :=
  loadAt 0 i ⋆ₘ findTop ⋆ₘ loadAt 0 i ⋆ₘ .cpu auxBase ⋆ₘ readSeed

theorem divisionStartLen (i : ℕ) : (divisionStart i).len = 2*i+33 := by
  have hb : auxBase.len = 4 := by decide
  have he : readSeed.len = 7 := by decide
  rw [divisionStart,Code.len,Code.len,Code.len,Code.len,loadAtLen,findTopLen,he,Code.len,hb]
  omega

theorem divisionStartSpec (hr : AuxRoom m N b w) (hu : AuxData N b M) (hs : Registers N b s)
    (ha : w ≤ b*count a) (hi : i < m) (hm : M i = (d:Word w))
    (hd : 0 < d) (hx : d < 2^L) (hw : L+b ≤ w) :
    ∃ t j, Run m (divisionStart i) s M t M j ∧ j ≤ 2*i+9*count a+25 ∧
      Registers N b t ∧ t 0 = alu .add (b:Word w) (Nat.log 2 d:Word w) ∧
      (t 2,t 1) = wordSeed (auxView N M) (d:Word w) (b:Word w) (Nat.log 2 d:Word w) := by
  let r := set (scratch s i) 0 (M i)
  have hr0 : (r 0).val = d := by
    change (M i).val = _
    rw [hm,valNat (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega : L ≤ w)))]
  have hg : Registers N b r := ⟨hs.shift,hs.mask,hs.base⟩
  obtain ⟨t,j,hj,hk,ht,_,hv⟩ := findTopSpec hr hu hg (by rw [hr0]; exact hd) ha
  rw [hr0] at hv
  let q := set (scratch t i) 0 (M i)
  have hq : Registers N b q := ⟨ht.shift,ht.mask,ht.base⟩
  obtain ⟨hc,hs',hb,he,_,hf⟩ := auxBaseSpec hr hq (M 0)
  have he' : atAux q 0 = (d:Word w) := he.trans hm
  have hf' : atAux q 2 = (Nat.log 2 d:Word w) := hf.trans hv
  have hb' : atAux q 6 = (b:Word w) := by rw [← hs'.shift,castVal]
  have hi' := (seedRange hd hx hw).2
  rw [← he',← hf',← hb'] at hi'
  obtain ⟨v,hv',hg',hp,hu'⟩ := readSeedSpec hr hs' M hb hi'
  rw [hf',hb'] at hp
  rw [he',hf',hb'] at hu'
  refine ⟨v,_,.seq (loadAtSpec s M 0 hi hr.fits) (.seq hj
    (.seq (loadAtSpec t M 0 hi hr.fits) (.seq (.cpu hc) hv'))),by omega,hg',hp,hu'⟩


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
