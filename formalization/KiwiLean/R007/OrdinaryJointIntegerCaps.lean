import KiwiLean.R007.OrdinaryJointCapLaw

/-! Simultaneous fixed-mark approximation of both ends of the actual
integer comparison. The auxiliary law, the two stencils and both Borel
events are all fixed before the side/temperature sequence is chosen. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.Switch
open scoped ENNReal Topology MeasureTheory ProbabilityTheory

def ordinaryCompactComparison (K : ℕ) (a : ℝ) (m : ℕ) (b : ℕ → ℝ) : Set (ArrayPair m) :=
  ordinaryEarlyComparison K m b ∩ ordinaryLateComparison a m b

def ordinaryCapEvent {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {j p : ℕ} (L T : ℝ) (v : Fin (p+1) → Driving)
    (A : Set (OrdinaryCapAux Ω j × (EntranceCellIndex j → ℝ)))
    (B : Set (OrdinaryCapAux Ω j × (Fin (p+1) → ℝ))) :
    Set (OrdinaryCapAux Ω j × Ω) :=
  {z | (z.1,rawCapRead J 0 (entranceLoad j) z.2) ∈ A ∧ (z.1,rawCapRead J (T-L) v z.2) ∈ B}

def ordinaryEntranceInput {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {m j : ℕ} (big : (2^j)^2 ≤ m)
    (z : (Ω × Ω) × (PacketIndex m → unitInterval × unitInterval)) : EntranceMark j :=
  ((sheetRead J (entranceLoad j) z.1.1,sheetRead J (entranceLoad j) z.1.2),
    fun b => z.2 (entranceIndex big b))

theorem ordinary_entrance_input_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {m j : ℕ} (big : (2^j)^2 ≤ m) :
    Measurable (ordinaryEntranceInput J big) := by
  have E : Measurable (sheetRead J (entranceLoad j)) :=
    Measurable.of_eval (fun _ => eval_meas J _)
  exact ((E.comp (measurable_fst.comp measurable_fst)).prodMk
    (E.comp (measurable_snd.comp measurable_fst))).prodMk
      ((entrance_uniform_law big).measurable.comp measurable_snd)

theorem ordinary_joint_integer_caps {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {K : ℕ} (kp : 0 < K) {a η θ : ℝ} (ap : 0 < a) (au : a < 1)
    (hp : 0 < η) (tp : 0 < θ) :
    ∃ (j p : ℕ) (L : ℝ) (v : Fin (p+1) → Driving)
      (A : Set (OrdinaryCapAux Ω j × (EntranceCellIndex j → ℝ)))
      (B : Set (OrdinaryCapAux Ω j × (Fin (p+1) → ℝ))),
      (∀ i, sheetSupported (Ioc 0 L) (entranceLoad j i)) ∧
      (∀ i, sheetSupported (Ioc 0 L) (v i)) ∧ MeasurableSet A ∧ MeasurableSet B ∧
    ∀ {m : ℕ → ℕ} {M : ℕ → ℝ},
    Tendsto m atTop atTop → (∀ᶠ n in atTop, (m n : ℝ) ≤ M n) →
    Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ) →
    ∀ᶠ n in atTop, ∀ (hm : 0 < m n) (mp : 0 < M n) (lim : (m n : ℝ) ≤ M n)
      {ι : Type} [Countable ι] (t h : ι → ℝ),
      let T := log ((m n : ℝ)+1)
      1 ≤ T → (∀ i, t i ∈ Icc 0 T) → (∀ i, 0 ≤ h i) →
      ∀ b : ℕ → ℝ, (∀ k ≤ m n, |b k| ≤ k) →
      let S := {z | ∀ i, J (interior T (t i)) z ≤ h i}
      let Q := (((P.restrict S).prod P).prod P).prod (permanentUniforms (m n))
      let F := fun z => (permanentGibbsPair J hm mp lim z).swap
      |Q.real (F ⁻¹' ordinaryCompactComparison K a (m n) b) -
        ((ordinaryCapLaw P j).prod (P.restrict S)).real (ordinaryCapEvent J L T v A B)| ≤
        η * P.real S := by
  obtain ⟨j,_,_,left⟩ := ordinary_integer_entrance_cap law kp (half_pos hp)
  obtain ⟨p,R,_,_,H⟩ := ordinary_integer_exit_cap law ap au (half_pos hp) tp
  let L := max (R : ℝ) (log ((2:ℝ)^j))
  obtain ⟨v,D,hv,md,right⟩ := H L (le_max_left _ _)
  refine ⟨j,p,L,v,ordinaryLeftMark J j kp,ordinaryRightMark j D,
    entrance_load_supported (le_max_right _ _),hv,ordinary_left_mark_meas J j kp,
    ordinary_right_mark_meas j md,?_⟩
  intro m M ml cap heat
  filter_upwards [ml.eventually left,right ml cap heat,ml.eventually_ge_atTop K] with n l r km
  intro hm mp lim ι _ t h T time times levels b bound S Q F
  let G := F ⁻¹' ordinaryLateComparison a (m n) b
  let E := entranceData J l.1 ⁻¹' ordinaryEntranceMark j kp
  let D₀ := ordinaryEntranceInput J l.1 ⁻¹' ordinaryEntranceMark j kp
  have md₀ : MeasurableSet D₀ := (ordinary_entrance_mark_meas j kp).preimage
    (ordinary_entrance_input_meas J l.1)
  have he := l.2 l.1 hm mp lim t h time le_rfl times levels b (fun k hk =>
    (bound k (hk.trans km)).trans (Nat.cast_le.mpr hk)) G
  have hx := r hm mp lim t h time times levels b (fun k hk =>
    (bound k hk).trans (Nat.cast_le.mpr hk)) D₀ md₀
  have eq := ordinary_joint_cap_law J (P.restrict S) l.1 kp v md (T-L)
  dsimp only at he hx eq
  have he' : |Q.real (F ⁻¹' ordinaryCompactComparison K a (m n) b) - Q.real (E ∩ G)| ≤
      η / 2 * P.real S := by
    rw [ordinaryCompactComparison,Set.preimage_inter,inter_comm,inter_comm E G]
    exact he
  have hx' : |Q.real (E ∩ G) -
      ((ordinaryCapLaw P j).prod (P.restrict S)).real (ordinaryCapEvent J L T v
        (ordinaryLeftMark J j kp) (ordinaryRightMark j D))| ≤ η / 2 * P.real S := by
    unfold ordinaryCapEvent
    rw [← eq]
    exact hx
  exact (abs_sub_le _ (Q.real (E ∩ G)) _).trans ((add_le_add he' hx').trans_eq (by ring))

#print axioms ordinary_joint_integer_caps
end KiwiLean.R007.Gaussian
