import FastDirectionFetch
namespace Rectangles.Analysis.Digits.Fast.Direction
open Line Line.Fixed Safe Far Finset
open Nodal (orders)
open Series (Fraction asC)
open Parts (plus plusEq timesQ timesQEq minus minusEq integer integerEq dyadic dyadicEq powerQ powerQEq)
set_option maxHeartbeats 255000
set_option maxRecDepth 8192
variable {N s a b c n i j k m q : ℕ}

open Build
variable {d D l r e : ℕ}

open Level Transfer

theorem cellEq (N q n s d D e : ℕ) :
    packNear q n (gather N (store N table) s (denominator N)
      (atCell N s d e (Level.index N d D (store N table)))).data =
    packNear q n (gather N (store N Box.angles) s (denominator N)
      (atCell N s d e (Level.index N d D (store N Box.angles)))).data := by
  unfold atCell Level.index
  by_cases h : e/d-1 < N.sqrt/d
  · simp only [tabGet _ _ h]
    by_cases g : Transfer.cell N s (localSize N d) < Level.slots N d
    · simp only [tabGet _ _ g]
      exact gatherEq _ _ _ _ _ _ _ _ _
    · simp only [getFn _ _ g]
      rfl
  · simp [getFn _ _ h,gather]

theorem accessEq (N q n s d D e : ℕ) (v : BankZ) :
    emitPart q n (Level.reduce N s (access N (store N table)
      (Level.index N d D (store N table)) v s d D e).data).data =
    emitPart q n (Level.reduce N s (access N (store N Box.angles)
      (Level.index N d D (store N Box.angles)) v s d D e).data).data := by
  unfold access
  split
  · rfl
  · have hh := cellEq N q n s d D e
    unfold atCell at hh
    simp only [two,Series.get,Level.reduce,emitPart,hh]

def compress (N s q n e : ℕ) (v : Option Pieces) :=
  (emit q n (narrow N e n (Level.finish N s v).data).data).data

theorem prefixEq (N q n s e : ℕ) (L : Layers) (T : Cache) :
    compress N s q n e (readPrefix N s (Level.make N (store N table) L T) e).data =
    compress N s q n e (readPrefix N s (Level.make N (store N Box.angles) L T) e).data := by
  unfold readPrefix
  split
  · rfl
  · simp only [compress,Level.make,precompute,Level.finish,narrow,emit,accessEq]

theorem intervalEq (N q n s l r : ℕ) (L : Layers) (T : Cache) :
    (readInterval N s q n (Level.make N (store N table) L T) l r).data =
    (readInterval N s q n (Level.make N (store N Box.angles) L T) l r).data := by
  simp only [readInterval,withLeaves,extractRange,Level.query]
  split
  · exact Prod.ext (prefixEq N q n s r L T) (prefixEq N q n s (l-1) L T)
  · rfl

theorem collectEq (N q n d : ℕ) (p : Bool) (L : Layers) (T : Cache) (v : RowTables)
    (r : Batch.Requests d) :
    Batch.collect d n q N p (Level.make N (store N table) L T) v r =
    Batch.collect d n q N p (Level.make N (store N Box.angles) L T) v r := by
  simp only [Batch.collect,sampleInterval,intervalEq]

