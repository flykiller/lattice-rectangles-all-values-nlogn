import FastCellHelpers

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w a c m N k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells
open Line
variable {ι : Type} {v : ι → ℤ} {addr : ι → ℕ} {D : ℕ}

theorem castDecode (hw : 0 < w) (x : Word w) : (decode x : Word w) = x := by
  rw [decode,Int.cast_sub,Int.cast_natCast,castVal,addEq,highEq hw,Int.cast_pow,
    Int.cast_ofNat,add_sub_cancel_right]

theorem stored (hw : 0 < w) {x : Word w} {y : ℤ} (h : decode x = y) :
    x = (y : Word w) := by rw [← h,castDecode hw]

/-- Word width and division precision can be chosen after concatenation.
    A fragment has no halt instruction of its own. -/
structure Fragment where
  code : ℕ → ℕ → Code
  cost : ℕ → ℕ → ℕ
  length : ∀ a c, 1 ≤ a → (code a c).len ≤ cost a c
  cubic : ∀ c, Cubic (fun a ↦ cost a c)

namespace Fragment
variable {u v : Fragment} {P Q : Mem w → Prop}

def seq (u v : Fragment) : Fragment where
  code a c := u.code a c ⋆ₘ v.code a c
  cost a c := u.cost a c + v.cost a c
  length a c ha := Nat.add_le_add (u.length a c ha) (v.length a c ha)
  cubic c := (u.cubic c).add (v.cubic c)

def Works (u : Fragment) (a c m N : ℕ) (s : Bank w) (M : Mem w) (P : Mem w → Prop) : Prop :=
  ∃ t T b, Run m (u.code a c) s M t T b ∧ b ≤ u.cost a c ∧ Ready m N t T ∧ P T

theorem Works.weaken (h : u.Works a c m N s M P) (hp : ∀ T, P T → Q T) :
    u.Works a c m N s M Q := by
  obtain ⟨t,T,b,hr,hb,ht,he⟩ := h
  exact ⟨t,T,b,hr,hb,ht,hp T he⟩

theorem Works.seq (h : u.Works a c m N s M P)
    (j : ∀ t T, Ready m N t T → P T → v.Works a c m N t T Q) :
    (u.seq v).Works a c m N s M Q := by
  obtain ⟨t,T,b,hr,hb,ht,he⟩ := h
  obtain ⟨r,R,d,hr',hd,ht',he'⟩ := j t T ht he
  exact ⟨_,_,_,hr.seq hr',Nat.add_le_add hb hd,ht',he'⟩

def Finished (u : Fragment) (a c m N : ℕ) (s : Bank w) (M : Mem w) (P : Mem w → Prop) :=
  Fits (u.code a c).program N w m ∧
  ∃ (st : State w) (t b : ℕ),
    Runs (u.code a c).program m (⟨0,s,M⟩ : State w) st t b ∧
      t ≤ u.cost a c + 1 ∧ b ≤ 6*w*t ∧ Ready m N st.reg st.mem ∧ P st.mem

theorem finish (u : Fragment) (hc : 0 < c) :
    ∃ B, ∀ a ≥ B, divideWidth c ≤ a ∧
    ∀ N, 2^32 ≤ N → ∀ m (s : Bank (a*precision N)) (M : Mem (a*precision N)) P,
      Ready m N s M → u.Works a c m N s M P → u.Finished a c m N s M P := by
  obtain ⟨B,hb⟩ := (u.cubic c).room
  refine ⟨max B (divideWidth c)+1,?_⟩
  intro a ha
  have hd : divideWidth c ≤ a := by omega
  refine ⟨hd,?_⟩
  intro N hn m s M P h hu
  have hz : Size N (a*precision N) a c := ⟨hn,hc,hd,rfl⟩
  have hw := hz.digits.1
  have hs := h.space
  have hm := h.tables.room.fits
  have hl := (u.length a c (by omega)).trans_lt (hb a (by omega) N hn)
  obtain ⟨t,T,k,hk,hb',ht,hp⟩ := hu
  obtain ⟨b,hr,hr'⟩ := hk.finish (by omega) (by omega)
  exact ⟨Code.fits hs.le (hs.trans_le hm) hm hl,_,_,_,hr,Nat.succ_le_succ hb',hr',ht,hp⟩

end Fragment

def Stable (M T : Mem w) (k d : ℕ) := ∀ i ≥ 9, i < k ∨ k+d ≤ i → T i = M i

def Batch.fragment (addr : ι → ℕ) (k : ℕ) (fs : List (Formula ι)) : Fragment where
  code a c := code addr a c k fs
  cost a c := charge addr a c k fs
  length _ c ha := lenLe fs addr ha c k
  cubic c := cubic fs addr c k

theorem Batch.works (fs : List (Formula ι)) (g : Size N w a c) (h : Ready m N s M)
    (hi : Inputs addr v k M) (hv : valid v fs)
    (hb : ∀ i, Width.Small (D*precision N) (v i))
    (hk : 9 ≤ k) (hm : k+depth fs ≤ 2^32) (hc : scale D fs + 3 ≤ c) :
    (fragment addr k fs).Works a c m N s M
      (fun T ↦ results T k (fs.map (Formula.eval v)) ∧ Stable M T k (depth fs)) := by
  exact run fs g h hi hv hb hk (hm.trans g.large) hc

end Cells
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
