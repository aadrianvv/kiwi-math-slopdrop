import KiwiLean.R404.DriveLocal

/-! A bounded continuation can be evaluated against a fresh
configuration, conditional on both outputs of the local tree.
No independence between the outputs is required. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "μ" => siteLaw critical

theorem on_fresh {U : Set Site} {E : Set Config} (me : MeasurableSet E)
    (fresh : Fresh E U) {f : Config → ℂ} (read : Reads U f) (ok : Integrable f μ) :
    (∫ ω, E.indicator f ω ∂μ) = ∫ ω, E.indicator (fun _ => ∫ ν, f ν ∂μ) ω ∂μ := by
  let g := E.indicator (fun _ => (1:ℂ))
  have same (ω ν : Config) : E.indicator f (refresh U ω ν) = g ω * f ν := by
    have e := fresh (refresh U ω ν) ω (fun _ hx => refresh_out hx _ _)
    have h := read (refresh U ω ν) ν (fun _ hx => refresh_in hx _ _)
    by_cases mem : ω ∈ E
    · rw [indicator_of_mem (e.mpr mem),h,show g ω = 1 from indicator_of_mem mem _,one_mul]
    rw [indicator_of_notMem (mt e.mp mem),show g ω = 0 from indicator_of_notMem mem _,zero_mul]
  have mp := refresh_preserves U
  have move := integral_map (f:=E.indicator f) mp.measurable.aemeasurable
    (by rw [mp.map_eq];exact (ok.indicator me).aestronglyMeasurable)
  rw [mp.map_eq] at move
  rw [move]
  simp_rw [same]
  rw [integral_prod_mul,← integral_mul_const]
  congr 1
  ext ω
  by_cases mem : ω ∈ E <;> simp [g,mem]

variable {ι : Type} {X : ι → Frame} {i : ι} {ε K A : ℝ} (r : Round X i ε K A)

theorem conditional (g : ι × ℝ → Config → ℂ) (read : ∀ z, Reads (X z.1).sites (g z)) :
    (∫ ω, g (r.tree.result ω) ω ∂μ) = ∫ ω, (∫ ν, g (r.tree.result ω) ν ∂μ) ∂μ := by
  let s := r.tree.finite.toFinset
  let E := fun z => {ω | r.tree.result ω = z}
  let h := fun z (_ : Config) => ∫ ν, g z ν ∂μ
  have split (p : ι × ℝ → Config → ℂ) (ω) :
      p (r.tree.result ω) ω = ∑ z ∈ s, (E z).indicator (p z) ω := by
    rw [Finset.sum_eq_single (r.tree.result ω)]
    · exact (indicator_of_mem (show ω ∈ E _ from rfl) _).symm
    · intro z _ ne
      exact indicator_of_notMem (show ω ∉ E z from Ne.symm ne) _
    intro no
    exact (no (r.tree.finite.mem_toFinset.mpr ⟨ω,rfl⟩)).elim
  have good (z) (hz : z ∈ s) : Integrable (g z) μ := by
    obtain ⟨ω,rfl⟩ := r.tree.finite.mem_toFinset.mp hz
    exact (read _).integrable ((fe r).subset (r.tree.subset ω))
  change _ = ∫ ω, h (r.tree.result ω) ω ∂μ
  simp_rw [split g,split h]
  rw [integral_finsetSum _ (fun z hz => (good z hz).indicator (branch_measurable r z)),
      integral_finsetSum _ (fun z _ => (integrable_const _).indicator (branch_measurable r z))]
  exact Finset.sum_congr rfl fun z hz =>
    on_fresh (branch_measurable r z) (branch_fresh r z) (read _) (good z hz)

#print axioms conditional

end
end KiwiLean.R404.Triangular.Drive
