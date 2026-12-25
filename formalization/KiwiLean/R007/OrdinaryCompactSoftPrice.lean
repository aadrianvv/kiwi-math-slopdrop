import KiwiLean.R007.OrdinaryJointIntegerCaps
import KiwiLean.R007.SoftCapApproximation

/-! Compact-end price normalized by the Gaussian soft-wall probability.
At each precision this is approximated, uniformly over all permitted
integer thresholds, by a single fixed randomized pair of raw tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.P4a
open KiwiLean.R007.BlockApprox
open scoped ENNReal Topology MeasureTheory ProbabilityTheory

def ordinarySoftWall {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (T D η : ℝ) : Set Ω :=
  {z | ∀ q : ℚ, J (interior T (grid T q)) z ≤ softProfile T D η (grid T q)}

def ordinaryCompactMass {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (K : ℕ) (a D η : ℝ) (m : ℕ) (M : ℝ)
    (b : ℕ → ℝ) : ℝ :=
  if h : 0 < m ∧ 0 < M ∧ (m : ℝ) ≤ M then
    let T := log ((m : ℝ)+1)
    let Q := (((P.restrict (ordinarySoftWall J T D η)).prod P).prod P).prod (permanentUniforms m)
    let F := fun z => (permanentGibbsPair J h.1 h.2.1 h.2.2 z).swap
    Q.real (F ⁻¹' ordinaryCompactComparison K a m b)
  else 0

def ordinaryCompactPrice {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (K : ℕ) (a D η : ℝ) (m : ℕ) (M : ℝ)
    (b : ℕ → ℝ) : ℝ :=
  ordinaryCompactMass J K a D η m M b / softMass P J (log ((m : ℝ)+1)) D η

def ordinaryFixedPrice {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {j p : ℕ} (L D η : ℝ) (v : Fin (p+1) → Driving)
    (A : Set (OrdinaryCapAux Ω j × (EntranceCellIndex j → ℝ)))
    (B : Set (OrdinaryCapAux Ω j × (Fin (p+1) → ℝ))) (T : ℝ) : ℝ :=
  ((ordinaryCapLaw P j).prod P).real {z |
    (z.1,rawCapRead J 0 (entranceLoad j) z.2) ∈ A ∧ (z.1,rawCapRead J (T-L) v z.2) ∈ B ∧
    ∀ q : ℚ, J (interior T (grid T q)) z.2 ≤ softProfile T D η (grid T q)} / softMass P J T D η

theorem ordinary_fixed_price_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P)
    {j p : ℕ} (L D η : ℝ) (v : Fin (p+1) → Driving)
    {A : Set (OrdinaryCapAux Ω j × (EntranceCellIndex j → ℝ))}
    {B : Set (OrdinaryCapAux Ω j × (Fin (p+1) → ℝ))}
    (ma : MeasurableSet A) (mb : MeasurableSet B) (T : ℝ) :
    ordinaryFixedPrice J L D η v A B T =
      ((ordinaryCapLaw P j).prod (P.restrict (ordinarySoftWall J T D η))).real
        (ordinaryCapEvent J L T v A B) / softMass P J T D η := by
  have E := Measure.prod_restrict (μ:=ordinaryCapLaw P j) (ν:=P) Set.univ (ordinarySoftWall J T D η)
  rw [Measure.restrict_univ] at E
  have l : Measurable (rawCapRead J 0 (entranceLoad j)) := Measurable.of_eval (fun _ => eval_meas J _)
  have r : Measurable (rawCapRead J (T-L) v) := Measurable.of_eval (fun _ => eval_meas J _)
  have me : MeasurableSet (ordinaryCapEvent J L T v A B) :=
    (ma.preimage (measurable_fst.prodMk (l.comp measurable_snd))).inter
      (mb.preimage (measurable_fst.prodMk (r.comp measurable_snd)))
  rw [E,measureReal_restrict_apply me]
  unfold ordinaryFixedPrice
  congr 2
  ext z
  simp [ordinaryCapEvent,ordinarySoftWall,and_assoc]

theorem ordinary_side_log_tendsto {m : ℕ → ℕ} (ml : Tendsto m atTop atTop) :
    Tendsto (fun n => log ((m n : ℝ)+1)) atTop atTop :=
  Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp ml))

theorem ordinary_compact_soft_approximation {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {K : ℕ} (kp : 0 < K) {a D ε θ : ℝ} (ap : 0 < a) (au : a < 1)
    (dp : 0 ≤ D) (η : ℝ) (ep : 0 < ε) (tp : 0 < θ) :
    ∃ (j p : ℕ) (L : ℝ) (v : Fin (p+1) → Driving)
      (A : Set (OrdinaryCapAux Ω j × (EntranceCellIndex j → ℝ)))
      (B : Set (OrdinaryCapAux Ω j × (Fin (p+1) → ℝ))),
      (∀ i, sheetSupported (Ioc 0 L) (entranceLoad j i)) ∧
      (∀ i, sheetSupported (Ioc 0 L) (v i)) ∧ MeasurableSet A ∧ MeasurableSet B ∧
    ∀ {m : ℕ → ℕ} {M : ℕ → ℝ},
    Tendsto m atTop atTop → (∀ᶠ n in atTop, (m n : ℝ) ≤ M n) →
    Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ) →
    ∀ᶠ n in atTop, ∀ b : ℕ → ℝ, (∀ k ≤ m n, |b k| ≤ k) →
      |ordinaryCompactPrice J K a D η (m n) (M n) b -
        ordinaryFixedPrice J L D η v A B (log ((m n : ℝ)+1))| ≤ ε := by
  obtain ⟨j,p,L,v,A,B,su,sv,ma,mb,S⟩ := ordinary_joint_integer_caps law kp ap au ep tp
  refine ⟨j,p,L,v,A,B,su,sv,ma,mb,?_⟩
  intro m M ml cap heat
  filter_upwards [S ml cap heat,ml.eventually_gt_atTop 0,cap,
    (ordinary_side_log_tendsto ml).eventually_ge_atTop 1] with n approx hm lim time
  intro b bound
  let T := log ((m n : ℝ)+1)
  have mp : 0 < M n := lt_of_lt_of_le (by exact_mod_cast hm) lim
  have H := approx hm mp lim (grid T) (fun q => softProfile T D η (grid T q))
    time (grid_mem (zero_le_one.trans time)) (fun _ => mul_nonneg dp (exp_pos _).le) b bound
  rw [ordinaryCompactPrice,ordinaryCompactMass,dite_eq_left ⟨hm,mp,lim⟩,
    ordinary_fixed_price_eq J L D η v ma mb,← sub_div,abs_div]
  have z0 : 0 ≤ softMass P J T D η := measureReal_nonneg
  rcases z0.eq_or_lt with z|z
  · rw [← z,abs_zero,div_zero]
    exact ep.le
  · rw [abs_of_pos z]
    exact (div_le_iff₀ z).mpr H

#print axioms ordinary_compact_soft_approximation
end KiwiLean.R007.Gaussian
