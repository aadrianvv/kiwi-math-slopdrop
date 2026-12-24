import KiwiLean.R404.Dec24ShapeTerminalEnergy
import KiwiLean.R404.TriangularVolumeMomentScale

/-! Any spatial m-test of norm H, supported in [-K,K]² after rescaling, has
uniformly controlled true terminal L² energy. This is a fixed-box application
of the original whole-plane VOLUME (2) estimate, not an independence bound. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory Finset
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction Topology

def shapeSiteBox (R K : ℝ) : Finset Site := (finite_latticeBox (K*R)).toFinset
def shapeTupleBox (m : ℕ) (R K : ℝ) : Finset (Fin m→Site) :=
  Fintype.piFinset (fun _ => shapeSiteBox R K)

theorem shape_box_card (R K : ℝ) (ω : Config) :
    (((shapeSiteBox R K).filter (fun z=>z∈originCluster ω)).card:ℝ)=truncatedVolume (K*R) ω := by
  have eq : ((((shapeSiteBox R K).filter (fun z=>z∈originCluster ω)):Finset Site):Set Site) =
      originCluster ω ∩ latticeBox (K*R) := by
    ext z; simp [shapeSiteBox,and_comm]
  unfold truncatedVolume
  rw [←eq,Set.encard_coe_eq_coe_finsetCard,ENat.toNat_natCast]

theorem markedPos_spatial_le {m : ℕ} (pR : ℝ) {R K H : ℝ}
    (w : (Fin m→Site)→ℂ)
    (bound : ∀x∈shapeTupleBox m R K,‖w x‖≤H/(pR^m)) (ω : Config) :
    markedPos (shapeTupleBox m R K) w ω ≤ H*(truncatedVolume (K*R) ω /pR)^m := by
  apply (marked_weight_le_box (shapeSiteBox R K) w bound ω).trans_eq
  rw [shape_box_card,div_pow]; ring

theorem marked_energy_sq_budget {m : ℕ} (mp : 0<m) {R K H A r : ℝ}
    (R1 : 1≤R) (K1 : 1≤K) (_H0 : 0≤H)
    (p : Set.Icc (0:ℝ) 1) (A0 : 0≤A)
    (arm : ∀ L:ℕ,0<L → (L:ℝ)≤(K*R)/2 →
      (siteLaw p).real {ω|(L:ℝ≥0∞)≤clusterRadius ω}≤A*(L:ℝ)^(-armExponent))
    (w : (Fin m→Site)→ℂ)
    (wb : ∀x∈shapeTupleBox m R K, ‖w x‖≤H/((R^volumeExponent)^m)) :
    R^armExponent*(markedEnergy p r (shapeTupleBox m R K) w)^2 ≤
      H^2*((latticeVolumeMomentConstant A*K^volumeExponent)^(m*2)*((m*2).factorial:ℝ)) := by
  let S := markedTerminal r
  let g := markedPos (shapeTupleBox m R K) w
  let v (ω:Config) := truncatedVolume (K*R) ω/R^volumeExponent
  have rp : 0<R := zero_lt_one.trans_le R1
  have vn (ω:Config) : 0≤v ω := div_nonneg (truncatedVolume_nonneg ..) (Real.rpow_nonneg rp.le _)
  have gs : IntegrableOn (fun ω=>(g ω)^2) S (siteLaw p) :=
    ((memLp_two_iff_integrable_sq (markedPos_memLp p _ w).aestronglyMeasurable).mp (by simpa [g] using (markedPos_memLp p (shapeTupleBox m R K) w))).integrableOn
  have vi : Integrable (fun ω=>(v ω)^(m*2)) (siteLaw p) := by
    simp only [v,div_pow]
    exact (integrable_truncatedVolume_pow (K*R) (m*2) (siteLaw p)).div_const _
  have pt (ω:Config) : g ω^2 ≤ H^2*(v ω)^(m*2) := by
    have hh := markedPos_spatial_le (R^volumeExponent) w wb ω
    have nn := shapePoly_pos (shapeTupleBox m R K) w ω
    change (markedPos (shapeTupleBox m R K) w ω)^2 ≤ H^2*(truncatedVolume (K*R) ω/R^volumeExponent)^(m*2)
    exact (pow_le_pow_left₀ nn hh 2).trans_eq (by rw [mul_pow,← pow_mul])
  have raw := (setIntegral_mono_ae gs (vi.const_mul (H^2)).integrableOn (ae_of_all _ pt)).trans
    (setIntegral_le_integral (vi.const_mul (H^2)) (ae_of_all _ (fun ω=>mul_nonneg (sq_nonneg H) (pow_nonneg (vn ω) _))))
  rw [integral_const_mul] at raw
  unfold markedEnergy
  rw [Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))]
  have mpos : 0<m*2 := by omega
  calc
    _ ≤ R^armExponent*(H^2*(∫ω, (v ω)^(m*2) ∂siteLaw p)) :=
      mul_le_mul_of_nonneg_left raw (Real.rpow_nonneg rp.le _)
    _ = H^2*(R^armExponent*(∫ω, (v ω)^(m*2) ∂siteLaw p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (normalized_truncatedVolume_pow_le_Volume2 R1 K1 mpos p A0 arm) (sq_nonneg _)

#print axioms marked_energy_sq_budget
end KiwiLean.R404.Triangular
end
