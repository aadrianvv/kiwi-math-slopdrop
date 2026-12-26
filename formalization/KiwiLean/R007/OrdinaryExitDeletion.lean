import KiwiLean.R007.OrdinaryWhitePrefix
import KiwiLean.R007.OrdinaryExitPairTransfer

/-! The discarded physical prefix is one common scalar for all later
cuts. This includes arbitrary partial dyadic packets. Its relative price
does not depend on the number of cuts in the exit mesh. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.Switch.Low KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier
open scoped ENNReal RealInnerProductSpace

theorem ordinary_exit_coeff_bound {m : ℕ} (hm : 0 < m) {M : ℝ} (mp : 0 < M) (lim : (m : ℝ) ≤ M)
    (reserve : Bool) {j : ℕ} (hj : j ∈ Finset.Ico 1 (m+1)) :
    |ordinaryExitCoeff reserve m M j| ≤ 2 := by
  obtain ⟨p,q⟩ := Finset.mem_Ico.mp hj
  obtain ⟨⟨b,i⟩,rfl⟩ := (cellAddress_range hm j).mpr ⟨p,Nat.lt_succ_iff.mp q⟩
  have hp := hybrid_heat_pos mp b i.val
  have h1 := hybrid_heat_cap hm mp lim b i.isLt
  have s0 := cell_sd_positive hp
  have s2 : cellSD (hybridHeat M b i.val) ≤ 2 := by
    linarith only [h1,(le_abs_self _).trans (cell_sd_cost hp h1)]
  have g := hybrid_gain_bounds hm b i
  have f := keep_gain_facts g.1 g.2
  have bound (y : ℝ) (yp : 0 ≤ y) (yu : y ≤ 1) :
      |cellSD (hybridHeat M b i.val) * y| ≤ 2 := by
    rw [abs_of_nonneg (mul_nonneg s0.le yp)]
    exact (mul_le_of_le_one_right s0.le yu).trans s2
  have e := physical_hybrid_coincide M b i
  cases reserve with
  | false =>
    simp only [ordinaryExitCoeff,Bool.false_eq_true,ite_false,hybridOwnCoeff,cellAddress,e.1,e.2,
      add_sub_cancel]
    exact bound _ f.2.1 f.2.2.1
  | true =>
    simp only [ordinaryExitCoeff,ite_true,hybridReserveCoeff,cellAddress,e.1,e.2]
    exact bound _ g.1 g.2

theorem ordinary_exit_prefix_size (m : ℕ) {ε : ℝ} (ep : 0 < ε) (eu : ε ≤ 1) :
    let n := exitAddress (m+1) ε
    n+1 = ⌈ε * ((m : ℝ)+1)⌉₊ ∧ n ≤ m ∧ (n : ℝ) < ε * ((m : ℝ)+1) := by
  intro n
  have p := Nat.ceil_pos.mpr (show 0 < ε * ((m : ℝ)+1) by positivity)
  have succ : n+1 = ⌈ε * ((m : ℝ)+1)⌉₊ := by
    simp only [n,exitAddress,Nat.cast_add,Nat.cast_one,Nat.sub_add_cancel p]
  have low : (n : ℝ) < ε * ((m : ℝ)+1) := Nat.lt_ceil.mp (by omega)
  have endp : (n : ℝ) < (m : ℝ)+1 :=
    low.trans_le (mul_le_of_le_one_left (by positivity) eu)
  exact ⟨succ,Nat.lt_succ_iff.mp (by exact_mod_cast endp),low⟩

def ordinaryExitPrefix {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (reserve : Bool) (m : ℕ) (M ε : ℝ) (z : Ω) : ℝ :=
  (∑ i ∈ Finset.Ico 1 (exitAddress (m+1) ε+1),
    ordinaryExitCoeff reserve m M i * J (logCell i) z) / sqrt ((m : ℝ)+1)

theorem ordinary_exit_prefix_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (reserve : Bool) (m : ℕ) (M ε : ℝ) :
    let s := Finset.Ico 1 (exitAddress (m+1) ε+1)
    ordinaryExitPrefix J reserve m M ε =ᵐ[P] fun z =>
      J (finiteCellLoad s (ordinaryExitCoeff reserve m M)) z / sqrt ((m : ℝ)+1) := by
  intro s
  let w := ordinaryExitCoeff reserve m M
  let g := fun i => w i • J (logCell i)
  have eq : J (finiteCellLoad s w) = ∑ i ∈ s, g i := by
    simp only [finiteCellLoad,g,map_sum,map_smul]
  have r (i : ℕ) : ⇑(g i) =ᵐ[P] fun z => w i * J (logCell i) z := Lp.coeFn_smul _ _
  filter_upwards [Lp.coeFn_finsetSum s g,ae_all_iff.mpr r] with z a b
  rw [eq,a,Finset.sum_apply]
  unfold ordinaryExitPrefix
  exact congrArg (· / sqrt ((m : ℝ)+1)) (Finset.sum_congr rfl fun i _ => (b i).symm)

theorem retained_exit_prefix_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ}, 0 < m → ∀ {M ε : ℝ}, 0 < M → (m : ℝ) ≤ M → 0 < ε → ε ≤ 1 →
    ∀ (reserve : Bool) {ι : Type} [Countable ι] (t h : ι → ℝ),
      let T := log ((m : ℝ)+1)
      1 ≤ T → (∀ i, t i ∈ Icc 0 T) → (∀ i, 0 ≤ h i) →
      ∀ {δ : ℝ}, 0 < δ →
      let A := {z | ∀ i, J (interior T (t i)) z ≤ h i}
      (P.restrict A).real {z | δ ≤ |ordinaryExitPrefix J reserve m M ε z|} ≤
        P.real A * C * sqrt ε / δ := by
  obtain ⟨C,c0,S⟩ := retained_white_prefix law
  refine ⟨C,c0,?_⟩
  intro m hm M ε mp lim ep eu r ι _ t h T time times levels δ dp A
  let n := exitAddress (m+1) ε
  let N := (m : ℝ)+1
  let u := finiteCellLoad (Finset.Ico 1 (n+1)) (ordinaryExitCoeff r m M)
  obtain ⟨_,nm,nsmall⟩ := ordinary_exit_prefix_size m ep eu
  have nN : log ((n : ℝ)+1) ≤ T := Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ nm)
  have B : (∫ z, |J u z| ∂P.restrict A) ≤ P.real A * C * sqrt (n : ℝ) :=
    S t h time times levels (ordinaryExitCoeff r m M) n nN (fun i hi =>
      ordinary_exit_coeff_bound hm mp lim r (Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hi).1,(Finset.mem_Ico.mp hi).2.trans_le (Nat.succ_le_succ nm)⟩))
  have Np : 0 < N := by unfold N; positivity
  have sp := sqrt_pos.mpr Np
  have comp : {z | δ ≤ |ordinaryExitPrefix J r m M ε z|} =ᵐ[P.restrict A]
      {z | δ * sqrt N ≤ |J u z|} := by
    filter_upwards [ae_restrict_of_ae (ordinary_exit_prefix_ae J r m M ε)] with z eq
    apply propext
    rw [eq,abs_div,abs_of_pos sp,le_div_iff₀ sp]
  have I : Integrable (fun z => |J u z|) (P.restrict A) :=
    ((Lp.memLp (J u)).integrable (by norm_num)).abs.restrict
  have mark := mul_meas_ge_le_integral_of_nonneg (μ := P.restrict A) (f := fun z => |J u z|)
    (ae_of_all _ fun _ => abs_nonneg _) I (δ * sqrt N)
  have size : sqrt (n : ℝ) ≤ sqrt ε * sqrt N := by
    rw [← Real.sqrt_mul ep.le]
    exact sqrt_le_sqrt nsmall.le
  rw [measureReal_congr comp]
  apply (le_div_iff₀ dp).mpr
  apply le_of_mul_le_mul_right _ sp
  have E := mark.trans (B.trans (mul_le_mul_of_nonneg_left size (mul_nonneg measureReal_nonneg c0)))
  linarith only [E]

#print axioms ordinary_exit_coeff_bound
#print axioms retained_exit_prefix_tail
end KiwiLean.R007.Gaussian
