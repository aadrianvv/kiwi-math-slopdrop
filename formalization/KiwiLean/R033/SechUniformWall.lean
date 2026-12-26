import KiwiLean.R033.SechUnitPrice
import KiwiLean.R007.GaussianManyBlocks

/-! A constant positive wall on an arbitrary finite interval costs
at most an exponential in its height times the number of unit cells. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem sech_unit_floor (G : PathLaw stationary) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ {ι : Type} [Countable ι] (u : ℝ) (t : ι → ℝ),
      (∀ i, t i ∈ Icc u (u+1)) → p ≤ G.μ.real {w | ∀ i, G.X (t i) w ≤ -1} := by
  obtain ⟨p,hp,H⟩ := negative_grid_mass G 1 zero_le_one
  refine ⟨min p 1,lt_min hp zero_lt_one,min_le_right _ _,?_⟩
  intro ι _ u t loc
  apply ge_of_tendsto (finite_test_limit (μ:=G.μ) (fun i => G.meas (t i)) (fun _ => -(1:ℝ)))
  apply Eventually.of_forall
  intro s
  classical
  by_cases q : s.Nonempty
  · let : Nonempty (↥s) := ⟨⟨q.choose,q.choose_spec⟩⟩
    exact (min_le_left _ _).trans (H u (fun i : s => t i) (fun i => loc i))
  have em : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp q
  subst s
  have I : {w | (fun i : (↥(∅ : Finset ι)) => G.X (t i) w) ≤ (fun _ => -(1:ℝ))} = univ := by
    ext w
    simp
  simpa only [Orthant,I,probReal_univ] using (min_le_right p 1)

theorem sech_uniform_wall (G : PathLaw stationary) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {T b : ℝ}, 0 ≤ T → 0 ≤ b →
      G.μ.real (below G.X (Icc 0 T) (fun _ => b)) ≤
        exp (L*(T+1)*b) * survival G.samples G.μ T := by
  obtain ⟨p,hp,p1,H⟩ := sech_unit_floor G
  have lp : 0 ≤ -log p := neg_nonneg.mpr (log_nonpos hp.le p1)
  refine ⟨_,lp,?_⟩
  intro T b tp bp
  let s := Icc 0 T
  have ne : s.Nonempty := nonempty_Icc.mpr tp
  let := ne.to_subtype
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq (↥s)
  let t := fun k : ℕ => (z k : ℝ)
  let zone := fun k => ⌊t k⌋₊
  let N := ⌊T⌋₊ + 1
  have limit (k) : zone k < N := Nat.lt_succ_of_le (Nat.floor_mono (z k).property.2)
  have pay (j : ℕ) : p ≤ G.μ.real {w | ∀ i : {i // zone i = j}, G.X (t i) w ≤ -1} := by
    apply H j
    rintro ⟨i,rfl⟩
    change t i ∈ Icc _ _
    exact ⟨Nat.floor_le (z i).property.1,(Nat.lt_floor_add_one (t i)).le⟩
  have pos (u v) : 0 ≤ cov[G.X u,G.X v;G.μ] := by
    rw [G.covar]
    exact (inv_pos.mpr (cosh_pos _)).le
  have cmp := KiwiLean.R007.Gaussian.finite_block_comparison G.gaussian G.meas G.mean pos
    t (fun _ => 0) zone (fun _ => b) N (fun _ _ => le_rfl) (fun _ _ => bp) hp p1
    (fun j _ => pay j)
  simp only [ite_eq_left (limit _),zero_add,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at cmp
  have e (x : ℝ) : below G.X s (fun _ => x) = {w | ∀ i, G.X (t i) w ≤ x} := by
    ext w
    constructor
    · exact fun g i => g _ (z i).2
    · intro g y hy
      exact hz.induction_on (p := fun v => G.X v w ≤ x) ⟨y,hy⟩
        (isClosed_le ((G.cont w).comp continuous_subtype_val) continuous_const) g
  change G.μ.real (below G.X s (fun _ => b)) ≤ _ * G.μ.real (below G.X s (fun _ => 0))
  rw [e,e]
  refine cmp.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) measureReal_nonneg)
  rw [mul_assoc]
  have lt : (N : ℝ) ≤ T+1 := by unfold N; push_cast; exact add_le_add_left (Nat.floor_le tp) _
  exact mul_le_mul_of_nonneg_left (mul_le_mul lt (min_le_left _ _) (le_min bp zero_le_one)
    (by positivity)) lp

#print axioms sech_uniform_wall
end KiwiLean.R033
