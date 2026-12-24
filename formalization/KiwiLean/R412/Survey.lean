import KiwiLean.R412.IntervalReadout

/-!
# R412: the sampled one-mesh for a long edge

An arbitrary spread witness supplies the final sample. Include
it literally, in addition to the chosen left representative.
The mesh may repeat its final parameter. All of its vertices
inherit the same population-wide original coordinate table.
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

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}

namespace Readout

variable (R : H.Readout O p F D)

structure Survey (e : E) (N : ℕ) where
  mesh : Mesh (graphMetric R.connected) D N
  first : mesh.z 0 = R.rep (H.src e)
  right : mesh.right = R.rep (H.dst e)
  pos : mesh.pos = R.pos
  len : mesh.length = O.length e
  inside : ∀ i ≤ N, R.Remote e (mesh.z i) (2*D) → R.edge (mesh.z i) = e

theorem remote_iff {a : ℝ} :
    R.Remote e x a ↔ a < gd G (R.rep (H.src e)) x ∧ a < gd G (R.rep (H.dst e)) x := by
  refine ⟨fun h => ⟨h _ (.inl rfl),h _ (.inr rfl)⟩,?_⟩
  rintro h u (rfl|rfl)
  · exact h.1
  exact h.2

theorem survey (hx : x ∈ Spread.cloud O F.send e) :
    ∃ N, ∃ U : R.Survey e N, U.mesh.z N = x := by
  obtain ⟨s,hs,hx⟩ := hx
  let N := ⌈s⌉₊+1
  let t (i : ℕ) := min (i:ℝ) s
  have ht (i : ℕ) : t i ∈ Set.Icc 0 (O.length e) :=
    ⟨le_min (Nat.cast_nonneg _) hs.1,(min_le_right ..).trans hs.2⟩
  have ht₀ : t 0 = 0 := by simp [t,hs.1]
  have htN : t N = s := by
    refine min_eq_right ((Nat.le_ceil s).trans ?_)
    exact_mod_cast Nat.le_succ _
  have ho : Monotone t := fun _ _ h => min_le_min (Nat.cast_le.mpr h) le_rfl
  have step (i : ℕ) : t (i+1) ≤ t i + 1 := by
    rcases le_total (i:ℝ) s with h|h
    · rw [show t i = (i:ℝ) from min_eq_left h]
      exact (min_le_left ..).trans_eq (Nat.cast_succ i)
    rw [show t i = s from min_eq_right h]
    exact (min_le_right ..).trans (le_add_of_nonneg_right zero_le_one)
  choose y hy using fun i => Spread.sample F (O.atPos e (t i))
  let z (i : ℕ) := if i = 0 then R.rep (H.src e) else if i = N then x else y i
  have hz₀ : z 0 = R.rep (H.src e) := by simp [z]
  have hzN : z N = x := by simp [z,N]
  have hz (i : ℕ) : dist (F.send (z i)) (O.atPos e (t i)) ≤ 1 := by
    by_cases hi : i = 0
    · rw [hi,hz₀,ht₀,R.target.start]
      exact R.near _
    by_cases hi' : i = N
    · rw [hi',hzN,htN]
      exact hx
    simpa only [z,ite_eq_right hi,ite_eq_right hi'] using hy i
  have hl (i : ℕ) (h : R.Remote e (z i) (2*D)) := R.lock (ht i) h (hz i)
  let M : Mesh (graphMetric R.connected) D N :=
    ⟨z,R.rep (H.dst e),t,O.length e,R.pos,fun _ _ h _ => ho h,fun i _ => step i,
     fun i j h _ => R.spread (hz i) (hz j) (ho h),by
       intro i _ h₁ h₂
       rw [hz₀] at h₁
       have hc := (hl i (R.remote_iff.mpr ⟨h₁,h₂⟩)).2
       exact ⟨hc.1.1,hc.1.2,hc.2⟩⟩
  exact ⟨N,⟨M,hz₀,rfl,rfl,rfl,fun i _ h => (hl i h).1⟩,hzN⟩

end Readout
end Diagram
end KiwiLean.R412.Routing
