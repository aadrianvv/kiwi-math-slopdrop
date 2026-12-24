import KiwiLean.R400.GoldbergCountedOrders
import KiwiLean.R400.GoldbergOrientedMarking

/-!
# The unrestricted holomorphic Goldberg class and its rotation orbit

The finite set below is required to contain exactly the zeros and
one-points in the open unit disk. The two positive unequal totals
count the actual analytic multiplicities; there is no constraint on
their values or on the size or configuration of the marked set.
-/

namespace KiwiLean.R400.GoldbergClass

open Set Metric Filter UpperExtremal FixedOppositeCover
open GoldbergMarkingOrientation
open scoped Topology

noncomputable section

def Eligible (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f unitDisk ∧ ∃ marks : Finset ℂ,
    (∀ z, z ∈ marks ↔ z ∈ unitDisk ∧ (f z = 0 ∨ f z = 1)) ∧
    0 < ∑ z ∈ marks, goldbergZeroMultiplicity f z ∧
    0 < ∑ z ∈ marks, goldbergOneMultiplicity f z ∧
    (∑ z ∈ marks, goldbergZeroMultiplicity f z) ≠
      (∑ z ∈ marks, goldbergOneMultiplicity f z)

def radii : Set ℝ := {r | ∃ f : ℂ → ℂ, Eligible f ∧ markedRadius f = r}

def A₂ : ℝ := sInf radii

def Orbit (f h : ℂ → ℂ) : Prop :=
  ∃ u : ℂ, ‖u‖ = 1 ∧
    (EqOn f (fun z => h (u*z)) unitDisk ∨ EqOn f (fun z => 1-h (u*z)) unitDisk)

theorem Eligible.complement {f : ℂ → ℂ} (e : Eligible f) :
    Eligible (orientedFunction true f) := by
  obtain ⟨analytic, marks, exactMarks, zero, one, diff⟩ := e
  refine ⟨orientedFunction_analytic true analytic, marks,
    orientedFunction_exact_marks true exactMarks, ?_, ?_, ?_⟩
  · simpa only [orientedFunction_zeroMultiplicity, ↓reduceIte] using one
  · simpa only [orientedFunction_oneMultiplicity, ↓reduceIte] using zero
  · simpa only [orientedFunction_zeroMultiplicity, orientedFunction_oneMultiplicity,
      ↓reduceIte] using Ne.symm diff

private theorem to_ball {z : ℂ} (h : z ∈ unitDisk) : z ∈ FixedOppositeRemovableLift.unitDisk := by
  rw [mem_ball, dist_zero_right]
  exact h

private theorem open_disk : IsOpen unitDisk := isOpen_lt continuous_norm continuous_const

private theorem rotation_attains {μ : ℝ} {h f : ℂ → ℂ} (q : Pair μ h)
    {u : ℂ} (unit : ‖u‖ = 1) (eq : EqOn f (fun z => h (u*z)) unitDisk) :
    Eligible f ∧ markedRadius f = μ := by
  classical
  let r : ℂ → ℂ := fun z => u*z
  let l := u⁻¹*(-(μ:ℂ))
  let p := u⁻¹*(μ:ℂ)
  have nz : u ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  have rotNorm (z : ℂ) : ‖r z‖ = ‖z‖ := by rw [show r z = u*z from rfl, norm_mul, unit, one_mul]
  have rl : r l = -(μ:ℂ) := mul_inv_cancel_left₀ nz _
  have rp : r p = (μ:ℂ) := mul_inv_cancel_left₀ nz _
  have size : ‖(μ:ℂ)‖ = μ := by rw [Complex.norm_real, Real.norm_of_nonneg q.positive.le]
  have nl : ‖l‖ = μ := by rw [← rotNorm l, rl, norm_neg, size]
  have np : ‖p‖ = μ := by rw [← rotNorm p, rp, size]
  have hl : l ∈ unitDisk := nl.trans_lt q.inside
  have hp : p ∈ unitDisk := np.trans_lt q.inside
  have fl : f l = 0 := (eq hl).trans ((congrArg h rl).trans q.at_zero)
  have fp : f p = 1 := (eq hp).trans ((congrArg h rp).trans q.at_one)
  have distinct : l ≠ p := fun e => zero_ne_one (fl.symm.trans ((congrArg f e).trans fp))
  have maps {z : ℂ} (hz : z ∈ unitDisk) : r z ∈ FixedOppositeRemovableLift.unitDisk :=
    to_ball ((rotNorm z).trans_lt hz)
  have germ {z : ℂ} (hz : z ∈ unitDisk) : f =ᶠ[𝓝 z] h ∘ r :=
    (open_disk.eventually_mem hz).mono (fun _ hw => eq hw)
  have an (z : ℂ) : AnalyticAt ℂ r z := analyticAt_const.mul analyticAt_id
  have der (z : ℂ) : deriv r z ≠ 0 := by
    have d : HasDerivAt r u z := by simpa [r] using (hasDerivAt_id' z).const_mul u
    rwa [d.deriv]
  have analytic : AnalyticOnNhd ℂ f unitDisk := fun z hz =>
    ((q.analytic _ (maps hz)).comp (an z)).congr (germ hz).symm
  have atZero : analyticOrderAt f l = ↑(2:ℕ) := by
    rw [analyticOrderAt_congr (germ hl), analyticOrderAt_comp_of_deriv_ne_zero (an l) (der l), rl]
    exact q.left_order
  have atOne : analyticOrderAt (fun z => f z - 1) p = ↑(1:ℕ) := by
    have eq1 : (fun z => f z - 1) =ᶠ[𝓝 p] (fun y => h y - 1) ∘ r :=
      (germ hp).mono (fun _ hw => congrArg (fun v => v-1) hw)
    rw [analyticOrderAt_congr eq1, analyticOrderAt_comp_of_deriv_ne_zero (an p) (der p), rp]
    exact q.right_order
  let marks : Finset ℂ := {l,p}
  have exactMarks (z : ℂ) : z ∈ marks ↔ z ∈ unitDisk ∧ (f z = 0 ∨ f z = 1) := by
    simp only [marks, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨hl, Or.inl fl⟩
      · exact ⟨hp, Or.inr fp⟩
    · rintro ⟨hz, hit | hit⟩
      · left
        exact mul_left_cancel₀ nz ((q.zero_only _ (maps hz) ((eq hz).symm.trans hit)).trans rl.symm)
      · right
        exact mul_left_cancel₀ nz ((q.one_only _ (maps hz) ((eq hz).symm.trans hit)).trans rp.symm)
  have zero : ∑ z ∈ marks, goldbergZeroMultiplicity f z = 2 := by
    simp [marks, distinct, goldbergZeroMultiplicity, fl, fp, analyticOrderNatAt, atZero]
  have one : ∑ z ∈ marks, goldbergOneMultiplicity f z = 1 := by
    simp [marks, distinct, goldbergOneMultiplicity, fl, fp, analyticOrderNatAt, atOne]
  refine ⟨⟨analytic, marks, exactMarks, by omega, by omega, by omega⟩, ?_⟩
  have setEq : norm '' {z | z ∈ unitDisk ∧ (f z = 0 ∨ f z = 1)} = {μ} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have m := (exactMarks z).mpr hz
      simp only [marks, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with rfl | rfl
      · exact nl
      · exact np
    · rintro rfl
      exact ⟨l, ⟨hl, Or.inl fl⟩, nl⟩
  rw [markedRadius, setEq, csSup_singleton]

theorem orbit_attains {μ : ℝ} {h f : ℂ → ℂ} (q : Pair μ h) (o : Orbit f h) :
    Eligible f ∧ markedRadius f = μ := by
  obtain ⟨u, unit, direct | opposite⟩ := o
  · exact rotation_attains q unit direct
  · have eq : EqOn (orientedFunction true f) (fun z => h (u*z)) unitDisk := by
      intro z hz
      change 1-f z = h (u*z)
      rw [opposite hz]
      exact sub_sub_cancel _ _
    obtain ⟨e, radius⟩ := rotation_attains q unit eq
    have back : orientedFunction true (orientedFunction true f) = f := by
      funext z
      exact sub_sub_cancel _ _
    rw [markedRadius] at radius
    simp only [orientedFunction_same_marked_points] at radius
    exact ⟨back ▸ e.complement, radius⟩

theorem pair_attains {μ : ℝ} {h : ℂ → ℂ} (q : Pair μ h) : Eligible h ∧ markedRadius h = μ :=
  orbit_attains q ⟨1, norm_one, Or.inl fun z _ => by simp only [one_mul]⟩

end
end KiwiLean.R400.GoldbergClass
