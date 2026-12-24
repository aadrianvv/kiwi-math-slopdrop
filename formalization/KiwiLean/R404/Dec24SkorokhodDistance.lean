import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic
/-! Read moving deterministic times directly in the printed Skorokhod
distance of Garban--Pete--Schramm, Prop. 4.1 and (4.1). We take the
infimum in extended nonnegative reals, so clocks with infinite distortion
are harmless. No hard-coded family of clocks on translated intervals,
almost-sure coupling, or continuity at the window endpoints is required. -/
noncomputable section
namespace KiwiLean.R404.GPSClockDistance
open Set Filter Order Topology
open scoped ENNReal
abbrev Window (K:ℝ):=Icc (-K) K
abbrev Change (K:ℝ):=Window K ≃o Window K

def logCost {K:ℝ}(e:Change K):ℝ≥0∞ :=
  ⨆ a:Window K,⨆ b:Window K,⨆ _:a<b,ENNReal.ofReal
    |Real.log (((e b:Window K):ℝ)-(e a:ℝ)) - Real.log ((b:ℝ)-(a:ℝ))|

/-- Difference of logarithms in `logCost` is exactly the printed
logarithm of the slope ratio on every nontrivial subinterval. -/
theorem log_ratio {K:ℝ}(e:Change K){a b:Window K}(lt:a<b):
    Real.log (((e b:ℝ)-(e a:ℝ))/((b:ℝ)-(a:ℝ)))=
      Real.log ((e b:ℝ)-(e a:ℝ))-Real.log ((b:ℝ)-(a:ℝ)) :=
  Real.log_div (sub_ne_zero.mpr (ne_of_gt (e.strictMono lt))) (sub_ne_zero.mpr (ne_of_gt lt))

def spatialCost {Z:Type*} [PseudoMetricSpace Z] {K:ℝ} (e:Change K) (x y:ℝ→Z):ℝ≥0∞ :=
  ⨆ s:Window K,ENNReal.ofReal (dist (x s.val) (y (e s).val))
def interval {Z:Type*} [PseudoMetricSpace Z] (K:ℝ)(x y:ℝ→Z):ℝ≥0∞ :=
  ⨅ e:Change K,max (logCost e) (spatialCost e x y)

theorem read_clock {Z:Type*} [PseudoMetricSpace Z] {K h:ℝ} {x y:ℝ→Z}
    (small:interval K x y<ENNReal.ofReal h):
    ∃e:Change K, (∀ a b:Window K,a<b →
       |Real.log (((e b:ℝ)-(e a:ℝ))/((b:ℝ)-(a:ℝ)))|<h) ∧
       ∀s:Window K,dist (x s.val) (y (e s).val)<h := by
  obtain ⟨e,good⟩:=iInf_lt_iff.mp small
  obtain ⟨L,S⟩:=max_lt_iff.mp good
  refine ⟨e,fun a b ab=>?_,fun s=>?_⟩
  · rw [log_ratio e ab]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mp
    apply lt_of_le_of_lt ?_ L
    unfold logCost
    refine le_iSup_of_le a (le_iSup_of_le b ?_)
    exact le_iSup (fun _ : a<b => ENNReal.ofReal
      |Real.log ((e b:ℝ)-(e a:ℝ))-Real.log ((b:ℝ)-(a:ℝ))|) ab
  · apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp
    exact (le_iSup_of_le s le_rfl).trans_lt S

theorem read_interior {Z:Type*} [PseudoMetricSpace Z] {K t:ℝ}
    (inside:t∈Ioo (-K) K) {x:ℕ→ℝ→Z} {y:ℝ→Z} {u:ℕ→ℝ}
    (near:∀ h:ℝ,0<h→∀ᶠ n in atTop,interval K (x n) y<ENNReal.ofReal h)
    (hu:Tendsto u atTop (𝓝 t)) (cy:ContinuousAt y t) :
    Tendsto (fun n=>x n (u n)) atTop (𝓝 (y t)) := by
  let base:Window K:=⟨-K,⟨le_rfl,inside.1.le.trans inside.2.le⟩⟩
  have fixes (e:Change K):e base=base:=by
    apply le_antisymm
    · have h:base≤e.symm base:=(e.symm base).property.1
      simpa only [OrderIso.apply_symm_apply] using e.monotone h
    · exact (e base).property.1
  let g (v:ℝ×ℝ):ℝ := -K+Real.exp v.1*(v.2+K)
  have gc:Continuous g:=by dsimp [g];fun_prop
  have at0:g (0,t)=t:=by dsimp [g];rw [Real.exp_zero,one_mul];ring
  have yc:ContinuousAt y (g (0,t)):=by rwa [at0]
  have cont:ContinuousAt (fun v:ℝ×ℝ=>y (g v)) (0,t):=yc.comp gc.continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨δ,dp,act⟩:=Metric.continuousAt_iff.mp cont (ε/2) (half_pos ep)
  let h:=min δ (ε/2)
  have hp:0<h:=lt_min dp (half_pos ep)
  filter_upwards [near h hp,hu (Ioo_mem_nhds inside.1 inside.2),Metric.tendsto_nhds.mp hu δ dp]
    with n sk interior close
  let s:Window K:=⟨u n,interior.1.le,interior.2.le⟩
  have bs:base<s:=interior.1
  obtain ⟨e,slopes,values⟩:=read_clock sk
  have a:(-K)<(e s:ℝ):=by
    have H:=e.strictMono bs
    rw [fixes e] at H
    exact H
  let c:=Real.log (((e s:ℝ)-(-K))/(u n-(-K)))
  have cc:|c|<h:=by
    have H:=slopes base s bs
    rw [fixes e] at H
    exact H
  have point:g (c,u n)=(e s:ℝ):=by
    dsimp [g,c]
    rw [Real.exp_log (div_pos (sub_pos.mpr a) (sub_pos.mpr interior.1))]
    simp only [sub_neg_eq_add]
    have nz:u n+K≠0:=by linarith only [interior.1]
    rw [div_mul_cancel₀ _ nz];ring
  have pr:dist (c,u n) (0,t)<δ:=by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
    exact ⟨cc.trans_le (min_le_left _ _),close⟩
  have enddist:=act pr
  change dist (y (g (c,u n))) (y (g (0,t)))<ε/2 at enddist
  rw [point,at0] at enddist
  exact (dist_triangle _ (y (e s).val) _).trans_lt
    (by have q:dist (x n (u n)) (y (e s).val)<ε/2:=(values s).trans_le (min_le_right _ _)
        linarith only [q,enddist])

#print axioms read_clock
#print axioms read_interior
end KiwiLean.R404.GPSClockDistance
