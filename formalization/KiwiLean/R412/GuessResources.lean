import KiwiLean.R412.LPClockCost
import KiwiLean.R412.RoundSuccess
import KiwiLean.R412.RandomTableBudget

/-!
# R412: uniform polynomial bounds

A resource is polynomial in a size parameter if one fixed exponent
works simultaneously on the entire input family. We use 2 + size
as base, so constants and sums fit the same convention including for
empty or singleton inputs.
-/

set_option autoImplicit false
namespace KiwiLean.R412

def Growth {α : Type*} (size cost : α → ℕ) :=
  ∃ k : ℕ, ∀ i, cost i ≤ (size i + 2)^k

namespace Growth

variable {α β : Type*} {r a b : α → ℕ}

theorem self (r : α → ℕ) : Growth r r :=
  ⟨1,fun i => by rw [pow_one]; exact Nat.le_add_right ..⟩

theorem const (n : ℕ) : Growth r (fun _ => n) :=
  ⟨n,fun i => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem mono (ha : Growth r a) (h : ∀ i, b i ≤ a i) : Growth r b := by
  obtain ⟨k,hk⟩ := ha
  exact ⟨k,fun i => (h i).trans (hk i)⟩

theorem small (h : ∀ i, a i ≤ r i) : Growth r a := (self r).mono h

theorem mul (ha : Growth r a) (hb : Growth r b) : Growth r (fun i => a i * b i) := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  exact ⟨k+l,fun i => (Nat.mul_le_mul (hk i) (hl i)).trans_eq (pow_add ..).symm⟩

theorem pow (ha : Growth r a) (d : ℕ) : Growth r (fun i => a i ^ d) := by
  obtain ⟨k,hk⟩ := ha
  exact ⟨k*d,fun i => (Nat.pow_le_pow_left (hk i) d).trans_eq (pow_mul ..).symm⟩

theorem add (ha : Growth r a) (hb : Growth r b) : Growth r (fun i => a i + b i) := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  refine ⟨max k l+1,fun i => ?_⟩
  have hh : 1 ≤ r i + 2 := by omega
  have h₁ := (hk i).trans (Nat.pow_le_pow_right hh (le_max_left k l))
  have h₂ := (hl i).trans (Nat.pow_le_pow_right hh (le_max_right k l))
  rw [pow_succ]
  exact (Nat.add_le_add h₁ h₂).trans ((mul_two _).symm.le.trans
    (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))

theorem succ (ha : Growth r a) : Growth r (fun i => a i + 1) := ha.add (const 1)

theorem trans (ha : Growth r a) (hb : Growth a b) : Growth r b := by
  obtain ⟨k,hk⟩ := hb
  exact ((ha.add (const 2)).pow k).mono hk

theorem pull (ha : Growth r a) (f : β → α) :
    Growth (fun i => r (f i)) (fun i => a (f i)) := by
  obtain ⟨k,hk⟩ := ha
  exact ⟨k,fun i => hk (f i)⟩

theorem clog (ha : Growth r a) (b : α → ℕ) :
    Growth r (fun i => Nat.clog (b i) (a i)) :=
  ha.mono (fun i => by
    by_cases h : 1 < b i
    · exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h _))
    rw [Nat.clog_of_left_le_one (le_of_not_gt h)]
    exact Nat.zero_le _)

#print axioms trans
end Growth
end KiwiLean.R412

/-!
# R412: the adaptive LP inspection charge is polynomial

Composition is at the level of the actual iteration counts. In
particular, the rescaling loop uses a polynomial in the *number*
of bits of the margin, not its reciprocal.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace KiwiLean.R412.Growth
open Adaptive Adaptive.ExactLP Bump.Clock.ExactClock

variable {ι : Type*} {r m n b A t l : ι → ℕ}

theorem vertex (M : Growth r m) (N : Growth r n) (B : Growth r b) :
    Growth r (fun i => vertexBits (m i) (n i) (b i)) :=
  M.mul ((M.add N).add (((const 2).mul B).mul (M.add (const 2))))

theorem rows (M : Growth r m) (N : Growth r n) :
    Growth r (fun i => rowCount (m i) (n i)) :=
  N.add (M.succ.add M.succ)

theorem slack (M : Growth r m) (N : Growth r n) (B : Growth r b) :
    Growth r (fun i => slackBits (m i) (n i) (b i)) :=
  vertex M.succ (rows M N) (((const 1).add B).add ((const 1).add B))

theorem rounds (M : Growth r m) (N : Growth r n) (B : Growth r b) :
    Growth r (fun i => outerCount (m i) (n i) (b i)) := by
  have H : Growth r (fun i => budget (m i) (n i) (b i)) :=
    (((B.add (const 2)).add M.succ).add M.succ).add (slack M N B).succ
  exact (const 256).mul ((((const 2).mul H).add (const 2)).mul (rows M N)).succ

theorem passes (M : Growth r m) (N : Growth r n) (B : Growth r b) :
    Growth r (fun i => innerCount (m i) (n i) (b i)) :=
  (((const 32).mul (rows M N)).mul (rounds M N B)).pow 2

theorem tests (M : Growth r m) (N : Growth r n) (L : Growth r l) (B : Growth r b) :
    Growth r (fun i => testCount (m i) (n i) (l i) (b i)) :=
  (rounds M N B).mul ((passes M N B).succ.mul (rows M L))

theorem cuts (M : Growth r m) (N : Growth r n) (B : Growth r b) :
    Growth r (fun i => depth (valueBits (m i) (n i) (b i))) :=
  ((const 2).mul (((B.mul M).add (vertex M N B)).add (B.add M))).add (const 3)

theorem query (M : Growth r m) (N : Growth r n) (B : Growth r b) :
    Growth r (fun i => queryBits (m i) (n i) (b i)) := by
  have W := ((cuts M N B).add (const 3)).add (const 2)
  have D := (W.add W.succ).add (B.add M)
  exact B.add (D.add D)

theorem lines (M : Growth r m) (N : Growth r n) (L : Growth r l) (B : Growth r b) :
    Growth r (fun i => lineCount (m i) (n i) (l i) (b i)) :=
  (cuts M N B).mul (tests M (N.add M.succ) (L.add M.succ) (query M N B))

theorem restarts (M : Growth r m) (H : Growth r A) :
    Growth r (fun i => outer (m i) (A i)) :=
  (((const 2048).mul M).mul (H.pow 2)).succ

theorem steps (M : Growth r m) (H : Growth r A) :
    Growth r (fun i => total (m i) (A i)) :=
  (restarts M H).mul ((((const 16384).mul M).mul (H.pow 2)).succ)

theorem solution (M : Growth r m) (N : Growth r n) (B : Growth r b) (H : Growth r A) :
    Growth r (fun i => solutionBits (m i) (n i) (b i) (A i)) := by
  have V := vertex M N B
  exact V.add ((V.add (((const 4096).mul M).mul (H.pow 2))).mul (steps M H))

theorem diff (B : Growth r b) (T : Growth r t) :
    Growth r (fun i => diffBits (b i) (t i)) := (B.add T).add (B.add T).succ

theorem direction (B : Growth r b) (H : Growth r A) :
    Growth r (fun i => directionBits (b i) (A i)) := by
  have W := ((const 8).mul (H.pow 2)).add H
  exact diff B.succ (diff B.succ (W.add W))

theorem inspection (M : Growth r m) (N : Growth r n) (L : Growth r l)
    (B : Growth r b) (H : Growth r A) :
    Growth r (fun i => lpInspections (m i) (n i) (l i) (b i) (A i)) := by
  have W := direction (solution M N B H) H
  have J := lines M N L (B.add (M.mul W.succ))
  exact (tests M N L B).add ((steps M H).succ.mul (M.succ.mul J))

#print axioms inspection
end KiwiLean.R412.Growth

/-!
# R412: the complete random tape is polynomial

Counts all allocated slots, including the ones a real execution may
skip after an early success, retry, or deterministic rejection. The
grid term uses the bit width, not the numerical denominator.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Growth
open Adaptive Bump.Exact Perturbation.Exact

variable {ι : Type*} {r n M N m t T e l w : ι → ℕ}

theorem cut (D : Growth r N) (V : Growth r n) :
    Growth r (fun i => cutBound (N i) (n i)) :=
  (const 1).add (D.succ.mul V)

theorem trials (V : Growth r n) (A : Growth r M) (D : Growth r N) (P : Growth r m) :
    Growth r (fun i => RandomClock.attempts (n i) (M i) (N i) (m i)) :=
  (const 2).mul ((restarts P (cut D V)).mul (D.succ.mul ((A.mul V).add (const 2))))

theorem batches (V : Growth r n) (A : Growth r M) (R : Growth r T) :
    Growth r (fun i => (M i+5)*n i*M i*T i) :=
  (((A.add (const 5)).mul V).mul A).mul R

theorem privateTape (V : Growth r n) (A : Growth r M) (D : Growth r N) (P : Growth r m)
    (R : Growth r T) :
    Growth r (fun i => RandomClock.tapeBits (n i) (M i) (N i) (m i) (T i)) :=
  (((batches V A R).mul ((A.mul V).add (const 2))).mul D.succ).mul (restarts P (cut D V))

theorem supply (V : Growth r n) (E : Growth r e) (A : Growth r M) (D : Growth r N)
    (P : Growth r m) (L : Growth r l) (W : Growth r w) (R : Growth r T) (B : Growth r t) :
    Growth r (fun i => supplyBits (n i) (e i) (M i) (N i) (m i) (l i) (w i) (T i) (t i)) := by
  have K := L.add (const 4)
  exact (privateTape V A D P R).add (((batches V A B).mul K).add
    (W.mul (E.mul (K.mul (A.mul V)))))

#print axioms supply
end KiwiLean.R412.Growth

/-!
# R412: the adaptive table and score widths are polynomial

This concerns exact rational sizes (numerator and denominator bits),
not just the number of arithmetic operations. A single common-grid
argument in ClockMemoryBits accounts for the complete history.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace KiwiLean.R412.Growth
open Adaptive Bump.Exact

variable {ι : Type*} {r a b l n m M N k u t d : ι → ℕ}

theorem sumBits (A : Growth r a) (K : Growth r k) :
    Growth r (fun i => Short.totalBits (a i) (k i)) :=
  (A.mul K).add (A.add K)

theorem subBits (A : Growth r a) :
    Growth r (fun i => Short.diffBits (a i)) := (A.add A).add (A.add A).succ

theorem dye (A : Growth r a) (L : Growth r l) :
    Growth r (fun i => Short.dyeBits (a i) (l i)) :=
  (const 2).mul (A.add (sumBits (subBits A) ((const 2).mul L).succ))

theorem coord (A : Growth r a) (L : Growth r l) (U : Growth r u) :
    Growth r (fun i => Strip.coordBits (a i) (l i) (u i)) :=
  (dye A L).add ((const 2).mul ((sumBits (subBits (dye A L)) U.succ).add A))

theorem radix (R : Growth r M) (B : Growth r b) :
    Growth r (fun i => Kit.radixBits (M i) (b i)) :=
  (const 16384).mul (R.add B).succ

theorem kit (R : Growth r M) (A : Growth r a) (W : Growth r t) (L : Growth r l)
    (U : Growth r u) (K : Growth r k) :
    Growth r (fun i => Tables.kitBits (M i) (a i) (t i) (l i) (u i) (k i)) := by
  have P := subBits (coord (radix R (A.add W)) L U)
  exact (A.add W).add ((const 2).mul ((sumBits P K).add A))

theorem table (V : Growth r n) (R : Growth r M) (D : Growth r N) (P : Growth r m)
    (L : Growth r l) (A : Growth r a) (U : Growth r u) (K : Growth r k)
    (J : Growth r d) (B : Growth r b) :
    Growth r (fun i => Tables.tableQueryBits (n i) (M i) (N i) (m i) (l i)
      (a i) (u i) (k i) (d i) (b i)) :=
  kit R A (solution P J B (cut D V)).succ L U K

theorem metric (V : Growth r n) (R : Growth r M) (D : Growth r N) (P : Growth r m)
    (L : Growth r l) (B : Growth r b) :
    Growth r (fun i => Kit.metricBits (n i) (M i) (N i) (m i) (l i) (b i)) := by
  have Q := (radix R B).mul (P.add (D.succ.add (D.succ.mul (V.mul V)).succ))
  have W := (radix R B).add V
  have F := W.add (W.succ.add ((const 2).mul L).succ)
  exact (Q.add Q).add (F.add D).succ

theorem score (V : Growth r n) (R : Growth r M) (D : Growth r N) (P : Growth r m)
    (L : Growth r l) (B : Growth r b) :
    Growth r (fun i => Kit.clockScoreBits (n i) (M i) (N i) (m i) (l i) (b i)) :=
  (const 128).mul (((radix R B).add (metric V R D P L B)).add R).succ

#print axioms table
#print axioms score
end KiwiLean.R412.Growth

/-!
# R412: the combined polynomial reserve for one compiled input

The three charges are different resources: random bits, row inspections,
and a precision bound for adaptive clock inputs and partition scores.
The exponent is fixed before the input dimensions are supplied. This is
not an assertion that the number of row inspections is a bit-time cost.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace KiwiLean.R412.Routing
open Adaptive Bump.Exact Bump.Clock.ExactClock Perturbation.Exact

structure SizeData where
  vertices : ℕ
  edges : ℕ
  depth : ℕ
  levels : ℕ
  gridWidth : ℕ
  generations : ℕ
  columns : ℕ
  rows : ℕ
  scan : ℕ
  coefficient : ℕ
  labels : ℕ
  raw : ℕ
  sites : ℕ
  parts : ℕ

namespace SizeData
variable (D : SizeData)

def size := D.vertices+D.edges+D.depth+D.levels+D.gridWidth+D.generations+
  D.columns+D.rows+D.scan+D.coefficient+D.labels+D.raw+D.sites+D.parts

def coins := supplyBits D.vertices D.edges (4096*D.depth) D.generations D.columns
  D.levels D.gridWidth
  (RandomClock.attempts D.vertices (4096*D.depth) D.generations D.columns) (2*(D.levels+4))

def calls := lpInspections D.columns D.rows D.scan D.coefficient
  (cutBound D.generations D.vertices)

def precision := Tables.tableQueryBits D.vertices (4096*D.depth) D.generations D.columns
  D.labels D.raw D.sites D.parts D.rows D.coefficient

def scores := Kit.clockScoreBits D.vertices (4096*D.depth) D.generations D.columns
  D.labels D.precision

def reserve := D.coins+D.calls+D.precision+D.scores

open Growth

theorem polynomial : Growth size reserve := by
  have V : Growth size vertices := small (fun d => by unfold size; omega)
  have E : Growth size edges := small (fun d => by unfold size; omega)
  have J : Growth size depth := small (fun d => by unfold size; omega)
  have L : Growth size levels := small (fun d => by unfold size; omega)
  have W : Growth size gridWidth := small (fun d => by unfold size; omega)
  have N : Growth size generations := small (fun d => by unfold size; omega)
  have M : Growth size columns := small (fun d => by unfold size; omega)
  have R : Growth size rows := small (fun d => by unfold size; omega)
  have S : Growth size scan := small (fun d => by unfold size; omega)
  have B : Growth size coefficient := small (fun d => by unfold size; omega)
  have T : Growth size labels := small (fun d => by unfold size; omega)
  have A : Growth size raw := small (fun d => by unfold size; omega)
  have U : Growth size sites := small (fun d => by unfold size; omega)
  have K : Growth size parts := small (fun d => by unfold size; omega)
  have F := (Growth.const 4096).mul J
  have h₁ : Growth size coins :=
    supply V E F N M L W (trials V F N M) ((Growth.const 2).mul (L.add (Growth.const 4)))
  have h₂ : Growth size calls := inspection M R S B (cut N V)
  have h₃ : Growth size precision := table V F N M T A U K R B
  have h₄ : Growth size scores := score V F N M T h₃
  exact ((h₁.add h₂).add h₃).add h₄

#print axioms polynomial
end SizeData
end KiwiLean.R412.Routing
