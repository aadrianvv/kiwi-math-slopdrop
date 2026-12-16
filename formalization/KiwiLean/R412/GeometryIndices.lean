import KiwiLean.R412.TileSchedule
import KiwiLean.R412.PolylogSource
import KiwiLean.R412.StretchIntegral
import KiwiLean.R412.IntervalPoints
import KiwiLean.R412.UsedSubdiagram

/-!
# R412: the approximation constant depends only on the host budget

Absorb the number of short and long directions, the halo scale,
the tree-list allowance and the maximum distortion unit into
one constant. The exponent is 31, independent of the host.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace KiwiLean.R412.Routing.Spread
open Perturbation

def capacity (h : ℕ) := h + directions h + extent h + 221188 + distanceUnit h h 1
def price (h : ℕ) := 2 * Polylog.factor (capacity h) 3 * (distanceUnit h h 1:ℝ)

theorem capacity_spec (h : ℕ) :
    h ≤ capacity h ∧ directions h ≤ capacity h ∧ extent h ≤ capacity h ∧
      221188 ≤ capacity h ∧ distanceUnit h h 1 ≤ capacity h := by
  unfold capacity
  omega

theorem allowance_le (h m : ℕ) :
    Stretch.allowance 55296 3 m ≤ capacity h * levels m^3 :=
  Nat.mul_le_mul_right _ (capacity_spec h).2.2.2.1

theorem size_bound {h i m n : ℕ} (hi : i ≤ h) (hn : n ≤ 4*m) :
    distanceUnit h i n ≤ 4*(capacity h+1)*m := by
  calc
    _ ≤ distanceUnit h h 1 * n := unit_upper hi _
    _ ≤ (capacity h+1) * (4*m) := Nat.mul_le_mul
      ((capacity_spec h).2.2.2.2.trans (Nat.le_succ _)) hn
    _ = _ := by ring

theorem price_pos {h : ℕ} (hh : 2 ≤ h) : 0 < price h := by
  have hp := Polylog.factor_pos (capacity h) 3
  have hu : 0 < h := by omega
  unfold price distanceUnit growth
  positivity

theorem price_le {h i n m : ℕ} (hi : i ≤ h) (hm : 2 ≤ m) :
    2 * Polylog.factor (capacity h) 3 * (distanceUnit h i n:ℝ) *
      Real.log (2*(m:ℝ))^(3+28) ≤ price h * n * Real.log (2*(m:ℝ))^31 := by
  have hp := Polylog.factor_pos (capacity h) 3
  have hu : (distanceUnit h i n:ℝ) ≤ (distanceUnit h h 1:ℝ) * n := by
    exact_mod_cast unit_upper hi n
  have hl : 0 ≤ Real.log (2*(m:ℝ)) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ 2*m from by omega))
  unfold price
  rw [mul_assoc (2 * Polylog.factor _ _) (distanceUnit h h 1:ℝ) n]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
    (pow_nonneg hl _)

end KiwiLean.R412.Routing.Spread
end

/-!
## the used graph may have standard finite labels

A reindexing changes no distances. In particular it changes
neither the metric space of the used witness nor its source
interpolation. This allows a fixed finite search over endpoints
rather than a choice over arbitrary vertex and edge types.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive

variable {V E V' E' Y : Type*} (i : V ≃ V') (j : E ≃ E')

theorem Journey.rename {w : E → ℝ} {a : E → ℝ → Y} {x y : Y} {d : ℝ}
    (h : Journey w a x y d) : Journey (w ∘ j.symm) (a ∘ j.symm) x y d := by
  induction h with
  | stay => exact .stay _
  | step e s t hs ht =>
    have he := Journey.step (w := w ∘ j.symm) (f := a ∘ j.symm)
      (j e) s t (by simpa using hs) (by simpa using ht)
    simpa using he
  | join _ _ ih ih' => exact .join ih ih'

namespace Diagram

def number (H : Diagram V E) : Diagram V' E' :=
  ⟨i ∘ H.src ∘ j.symm,i ∘ H.dst ∘ j.symm⟩

def numberInto (H : Diagram V E) : (H.number i j).IncidenceEmbedding H where
  vertex := i.symm.toEmbedding
  edge := j.symm.toEmbedding
  src _ := i.symm_apply_apply _
  dst _ := i.symm_apply_apply _

variable {H : Diagram V E} {u : V} {e : E} {w : E → ℝ} {s : ℝ}

theorem Whole.number [Fintype E] [Fintype E'] (h : H.Whole) : (H.number i j).Whole := by
  intro x y P hp
  have hh : H.Stable univ (P ∘ i) := by
    intro e _
    have h₀ := hp (j e) (mem_univ _)
    change P (i (H.src (j.symm (j e)))) ↔ P (i (H.dst (j.symm (j e)))) at h₀
    rw [j.symm_apply_apply] at h₀
    exact h₀
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (i.symm x) (i.symm y) _ hh

theorem Tip.number (h : H.Tip w e s u) :
    (H.number i j).Tip (w ∘ j.symm) (j e) s (i u) := by
  change (s = 0 ∧ i (H.src (j.symm (j e))) = i u) ∨
    (s = w (j.symm (j e)) ∧ i (H.dst (j.symm (j e))) = i u)
  rw [j.symm_apply_apply]
  rcases h with ⟨ht,hu⟩|⟨ht,hu⟩
  · exact .inl ⟨ht,congrArg i hu⟩
  exact .inr ⟨ht,congrArg i hu⟩

variable [MetricSpace Y]

def numberedHost (O : Host Y E) : Host Y E' where
  length := O.length ∘ j.symm
  atPos := O.atPos ∘ j.symm
  lip _ := O.lip _
  cover y := by
    obtain ⟨e,t,ht,hf⟩ := O.cover y
    exact ⟨j e,t,by simpa using ht,by simpa using hf⟩
  exit e s hs a t ht := O.exit _ _ hs _ _ ht

theorem Intrinsic.number {O : Host Y E} {p : V → Y} (A : H.Intrinsic O p) :
    (H.number i j).Intrinsic (numberedHost j O) (p ∘ i.symm) where
  nn _ := A.nn _
  start e := by
    change O.atPos (j.symm e) 0 = p (i.symm (i (H.src (j.symm e))))
    rw [i.symm_apply_apply]
    exact A.start _
  finish e := by
    change O.atPos (j.symm e) (O.length (j.symm e)) = p (i.symm (i (H.dst (j.symm e))))
    rw [i.symm_apply_apply]
    exact A.finish _
  positive _ := A.positive _
  aligned := by
    intro e s hs f t ht ha
    obtain ⟨e,rfl⟩ := j.surjective e
    obtain ⟨f,rfl⟩ := j.surjective f
    simp only [numberedHost,Function.comp_apply,Equiv.symm_apply_apply] at hs ht ha
    rcases A.aligned _ _ hs _ _ ht ha with ⟨he,hst⟩|⟨v,hv,hu⟩
    · exact .inl ⟨congrArg j he,hst⟩
    exact .inr ⟨i v,hv.number i j,hu.number i j⟩
  approx x y r hr := by
    obtain ⟨d,hd,hj⟩ := A.approx x y r hr
    exact ⟨d,hd,hj.rename j⟩

end Diagram
end KiwiLean.R412.Routing
end

#print axioms KiwiLean.R412.Routing.Spread.size_bound
#print axioms KiwiLean.R412.Routing.Spread.price_pos
#print axioms KiwiLean.R412.Routing.Spread.price_le
#print axioms KiwiLean.R412.Routing.Diagram.Whole.number
#print axioms KiwiLean.R412.Routing.Diagram.Intrinsic.number
