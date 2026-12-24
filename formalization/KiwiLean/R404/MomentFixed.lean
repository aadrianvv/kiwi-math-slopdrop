import KiwiLean.R404.MomentDominated
import KiwiLean.R404.MomentSnapshot

/-! # Reduction to pointwise estimates at finitely many distinct critical sites

The site positions are fixed in cell units. No point lies on a cell
edge for almost every tuple. The comparison is one-sided and requires
no pre-existing limiting probabilities or continuity theorem. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

theorem density_across {e γ η t u : ℝ} (gp : 0 < γ) (pos : 0 < η) {S : Finset Index}
    {B : Finset Site} (D : Finset Site) {k : ℕ} {y : Tuple k} (h : clean γ η y)
    (test : Function.Injective y → leAcross (fixed e γ S B y t) (fixed e γ S B y u)) :
    leAcross (fun i => density e γ S B D k η t i y) (fun i => density e γ S B D k η u i y) := by
  let ok := y ∈ domain D k ∧ Pairwise (fun a b => η < γ*dist (y a) (y b))
  have lim := spacing_limit gp pos.le h
  by_cases good : ok
  · have inj : Function.Injective y := by
      intro i j eq
      by_contra ne
      have price : η < γ*dist (y i) (y j) := good.2 ne
      rw [eq,dist_self,mul_zero] at price
      exact pos.not_gt price
    unfold leAcross at *
    refine (test inj).congr' ?_
    filter_upwards [left_mesh.eventually lim,right_mesh.eventually lim] with p l r
    rw [density_eq,density_eq,ite_eq_left ⟨good.1,l.mpr good.2⟩,ite_eq_left ⟨good.1,r.mpr good.2⟩]
  unfold leAcross
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [left_mesh.eventually lim,right_mesh.eventually lim] with p l r
  rw [density_eq,density_eq,ite_eq_right (fun m => good ⟨m.1,l.mp m.2⟩),
    ite_eq_right (fun m => good ⟨m.1,r.mp m.2⟩),sub_self,max_self]

def FixedTest (e γ : ℝ) (S : Finset Index) (B : Finset Site) (k : ℕ) : Prop :=
  ∀ t u : ℚ, 0 < t → t < u → u < 1 → ∀ᵐ y : Tuple k, Function.Injective y →
    leAcross (fixed e γ S B y t) (fixed e γ S B y u)

theorem probes_of_fixed {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {e γ : ℝ} (ep : 0 < e) (gp : 0 < γ) {S : Finset Index} {B : Finset Site}
    {k : ℕ} (input : FixedTest e γ S B k) (D : Finset Site) : ProbeTest e γ S B D k := by
  intro t u tp tu u1
  refine ((clean_scales γ k).and_eventually self_mem_nhdsWithin).mono fun η h => ?_
  have pos : 0 < η := h.2
  obtain ⟨H,int,dom⟩ := density_bound dp order ep gp pos D k
  let f := fun i => density e γ S B D k η t i
  let g := fun i => density e γ S B D k η u i
  have cmp : ∀ᵐ y, leAcross (fun i => f i y) (fun i => g i y) := by
    filter_upwards [h.1,input t u tp tu u1] with y clean point
    exact density_across gp pos D clean point
  have across := integral_across (f:=f) (g:=g) (fun _ => density_meas ..)
    (fun _ => density_meas ..) (fun _ _ => density_nn ..) (fun _ _ => density_nn ..)
    int (dom.mono fun _ all y => ⟨all _ _ _ y,all _ _ _ y⟩) cmp
  simp only [f,g,density_integral] at across
  exact across

def FixedTests (e : ℝ) : Prop :=
  ∀ S : Finset Index, ∃ᶠ γ in 𝓝[>] (0:ℝ), ∀ B : Finset Site, ∀ k : ℕ, FixedTest e γ S B k

theorem snapshot_of_fixed {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), FixedTests e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  apply snapshot_of_separated dp order
  refine (input.and_eventually self_mem_nhdsWithin).mono fun e h S => ?_
  exact ((h.1 S).and_eventually self_mem_nhdsWithin).mono fun γ g B D k =>
    probes_of_fixed dp order h.2 g.2 (g.1 B k) D

#print axioms probes_of_fixed
#print axioms snapshot_of_fixed
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
