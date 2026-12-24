import KiwiLean.R412.ClusterSpread

/-!
# R412: constant-speed walks with named monotone passages

Keep the parameter on every oriented edge, not just the image of
the walk. This lets a later unit ball be pulled back on a bounded
number of tracks. Zero-duration walks are admitted in order to
treat folded loops with no detour through the retained forest.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

structure March (T : Host Y E) (x y : Y) (d : ℝ) where
  run : ℝ → Y
  pieces : Finset (E × Bool)
  coord : E × Bool → ℝ → ℝ
  nn : 0 ≤ d
  start : run 0 = x
  finish : run d = y
  lip : ∀ s ∈ Set.Icc 0 d, ∀ t ∈ Set.Icc 0 d, dist (run s) (run t) ≤ |s-t|
  speed : ∀ i s t, |coord i s - coord i t| = |s-t|
  cover : 0 < d → ∀ t ∈ Set.Icc 0 d, ∃ i ∈ pieces,
    coord i t ∈ Set.Icc 0 (T.length i.1) ∧ run t = T.atPos i.1 (coord i t)

namespace March

variable {T : Host Y E} {x y : Y} {d : ℝ} (P : March T x y d)

def Hits (z : Y) := ∃ t ∈ Set.Icc 0 d, P.run t = z

def RunsOn (S : Finset E) := ∀ i ∈ P.pieces, i.1 ∈ S

def Onto (e : E) := ∀ t ∈ Set.Icc 0 (T.length e), P.Hits (T.atPos e t)

def stay (T : Host Y E) (x : Y) : March T x x 0 where
  run _ := x
  pieces := ∅
  coord _ t := t
  nn := le_rfl
  start := rfl
  finish := rfl
  lip := fun s _ t _ => by rw [dist_self]; exact abs_nonneg _
  speed := fun _ _ _ => rfl
  cover h := (lt_irrefl _ h).elim

def direct (e : E) (h : 0 ≤ T.length e) :
    March T (T.atPos e 0) (T.atPos e (T.length e)) (T.length e) where
  run := T.atPos e
  pieces := {(e,false)}
  coord _ t := t
  nn := h
  start := rfl
  finish := rfl
  lip s _ t _ := by
    simpa only [NNReal.coe_one,one_mul,Real.dist_eq]
      using lipschitzWith_iff_dist_le_mul.mp (T.lip e) s t
  speed := fun _ _ _ => rfl
  cover _ _ ht := ⟨_,mem_singleton_self _,ht,rfl⟩

def back (e : E) (h : 0 ≤ T.length e) :
    March T (T.atPos e (T.length e)) (T.atPos e 0) (T.length e) where
  run t := T.atPos e (T.length e-t)
  pieces := {(e,true)}
  coord _ t := T.length e-t
  nn := h
  start := by rw [sub_zero]
  finish := by rw [sub_self]
  lip s _ t _ := by
    have hu := lipschitzWith_iff_dist_le_mul.mp (T.lip e) (T.length e-s) (T.length e-t)
    rw [NNReal.coe_one,one_mul,Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm] at hu
    exact hu
  speed i s t := by rw [sub_sub_sub_cancel_left,abs_sub_comm]
  cover _ t ht := ⟨_,mem_singleton_self _,⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,rfl⟩

theorem direct_onto (e : E) (h : 0 ≤ T.length e) : (direct e h).Onto e :=
  fun t ht => ⟨t,ht,rfl⟩

theorem rebase {u v : Y} (hu : x = u) (hv : y = v) (e : E)
    (hr : P.RunsOn {e}) (ho : P.Onto e) :
    ∃ Q : March T u v d, Q.RunsOn {e} ∧ Q.Onto e := by
  subst u v
  exact ⟨P,hr,ho⟩

end March
end KiwiLean.R412.Routing
