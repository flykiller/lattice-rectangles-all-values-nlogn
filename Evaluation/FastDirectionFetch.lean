import FastDirectionPages
namespace Rectangles.Analysis.Digits.Fast.Direction
open Line Line.Fixed Safe Far Finset
open Nodal (orders)
open Series (Fraction asC)
open Parts (plus plusEq timesQ timesQEq minus minusEq integer integerEq dyadic dyadicEq powerQ powerQEq)
set_option maxHeartbeats 145000
set_option maxRecDepth 8192
variable {N s a b c n i j k m q : ℕ}

open Build
variable {d D l r e : ℕ}

open Level

theorem ignoreCode (q d : ℕ) (u : ChartZ) (h g : OrderCode) (p : Array VecZ) (v : Box.Block) :
    packNear q d (.box u (Box.bounds u.s h p,v)) =
    packNear q d (.box u (Box.bounds u.s g p,v)) := by
  have hr (i : ℕ) : readEnds (Box.bounds u.s h p) v i = readEnds (Box.bounds u.s g p) v i := rfl
  have hc : corners u (Box.bounds u.s h p) v = corners u (Box.bounds u.s g p) v := rfl
  have ht : takeAxis q d (Box.bounds u.s h p) v = takeAxis q d (Box.bounds u.s g p) v := by
    funext a
    simp only [takeAxis,hr]
  simp only [packNear,hc,collectAxes,ht]

noncomputable def extract (N q d : ℕ) (u : ChartZ) (_z : Shape) (k : Key) (p : Box.PageZ) :=
  let c := Box.code u.s.A u.s.a u.s.b p.directions
  let v := Box.fetch u.s.A (Box.getKeys N p.pages ((0,0),(0,0))) c
  let t := Box.fetch u.s.A (Box.getKeys N p.pages k) c
  packNear q d (.box u (Box.bounds u.s c v.order,t))

theorem extractEq (N q d : ℕ) (u : ChartZ) (z : Shape) (k : Key) (ha : u.s.A = 2^z.1) :
    extract N q d u z k (Box.page (store N table) z) =
    extract N q d u z k (Box.page (store N Box.angles) z) := by
  rcases pageCases N z with h|⟨h,g⟩
  · rw [h]
  · rw [h,g]
    simp only [extract,ha,readEq]
    exact ignoreCode _ _ _ _ _ _ _

theorem directEq (N q d : ℕ) (u : ChartZ) (k : Key)
    (ha : u.s.A = 2^Nat.clog 2 u.s.A) :
    packNear q d (.box u (Level.direct N (store N table) u (header N (store N table) u) k)) =
    packNear q d (.box u (Level.direct N (store N Box.angles) u (header N (store N Box.angles) u) k)) :=
  extractEq N q d u (Nat.clog 2 u.s.A,Nat.clog 2 u.s.B) k ha

theorem extentEq (I : ℤ × ℤ) (h : Strip.extent I ≠ 0) :
    Strip.extent I = 2^Nat.clog 2 (Strip.extent I) := by
  simp only [Strip.extent] at *
  by_cases hh : (I.2-I.1).toNat = 0
  · simp [hh] at h
  · simp only [ite_eq_right hh,Nat.clog_pow _ _ (by decide : 1 < 2)]

theorem gatherEq (N q d s m l r : ℕ) (x : ℤ) (y : ℕ) :
    packNear q d (gather N (store N table) x y (Level.prepare N (store N table) s m l r)).data =
    packNear q d (gather N (store N Box.angles) x y (Level.prepare N (store N Box.angles) s m l r)).data := by
  rw [(Level.gatherEq _ _ _ _ _).1,(Level.gatherEq _ _ _ _ _).1]
  simp only [Level.prepare]
  split
  · rfl
  · rename_i h
    simp only [Strip.flat,decide_eq_true_eq,not_or] at h
    rw [fetchBox,fetchBox]
    refine directEq _ _ _ _ _ ?_
    unfold Box.orient
    split
    · exact extentEq _ h.2
    · exact extentEq _ h.1

