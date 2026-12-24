import KiwiLean.R007.LowSurvivalLower

/-! # A shrinking charge window for the geometric low pair -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset Moments
open scoped ENNReal NNReal Classical Topology

variable {d : ℕ} {M : ℝ}

def charge (v : ArrayPair d) := arrayMass v.1 + arrayMass v.2

def dev (hM : 0 < M) (u : Fin d → ℕ) :=
  centeredStatistic (fun i => geomSuccess (boltzTilt M hM) i.val)
    (fun i => cellSize M i.val / √(d:ℝ)) u

def typical (hM : 0 < M) (d : ℕ) (R : ℝ) :=
  {v : ArrayPair d | |dev hM v.1| ≤ R ∧ |dev hM v.2| ≤ R}

theorem dev_change (hM : 0 < M) (hd : 0 < d) (u v : Fin d → ℕ) :
    (arrayMass u:ℝ) - arrayMass v = M * √(d:ℝ) * (dev hM u - dev hM v) := by
  unfold arrayMass dev centeredStatistic
  push_cast
  rw [←sum_sub_distrib,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold cellSize centeredGeo
  field_simp
  ring

theorem typical_range (hM : 0 < M) (hd : 0 < d) {R : ℝ} {u v : ArrayPair d}
    (hu : u ∈ typical hM d R) (hv : v ∈ typical hM d R) :
    |(charge u:ℝ)-charge v| ≤ M*√(d:ℝ)*(4*R) := by
  rw [charge,charge,Nat.cast_add,Nat.cast_add,add_sub_add_comm,
    dev_change hM hd,dev_change hM hd,←mul_add,abs_mul,abs_of_pos (by positivity : 0 < M*√(d:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hu.1,abs_le.mp hu.2,abs_le.mp hv.1,abs_le.mp hv.2]

theorem dev_tail (hM : 0 < M) (hd : 0 < d) {R : ℝ} (hr : 0 < R)
    {k : ℕ} (hk : 2 ≤ k) (ek : Even k) :
    (wingLaw (boltzTilt M hM) d).real {u | R < |dev hM u|} ≤ prefixMomentConstant k/R^k := by
  let h := cellSize M
  have hp (i : ℕ) : 0 < h i := by unfold h cellSize; positivity
  let p := fun i => expSuccess (h i) (hp i)
  let μ := wingLaw (boltzTilt M hM) d
  let ν := geometricChunk p (fun i => h i / √(d:ℝ)) d
  have he (i : ℕ) : geomSuccess (boltzTilt M hM) i = p i :=
    boltzmann_success_as_exp M hM i
  have hl : HasLaw (dev hM) ν μ := by
    unfold dev μ wingLaw
    simp_rw [he]
    exact (physical_letter_statistic p (fun i => h i / √(d:ℝ)) d).hasLaw
  have ht := true_geometric_prefix_moment h hp hd k hk ek (t:=d) le_rfl
  have hi : Integrable (fun u => |dev hM u|^k) μ :=
    hl.integrable_comp (f:=fun z : ℝ => |z|^k) ht.1
  have hu : (∫ u, |dev hM u|^k ∂μ) = Moments.moment ν k :=
    hl.integral_comp (f:=fun z : ℝ => |z|^k) (by fun_prop)
  have hc := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => by positivity) hi (R^k)
  rw [hu] at hc
  rw [le_div_iff₀' (by positivity)]
  apply le_trans _ (hc.trans ((le_add_of_nonneg_left zero_le_one).trans ht.2))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact measureReal_mono (fun _ hz => pow_le_pow_left₀ hr.le (le_of_lt hz) k)

theorem atypical_price (hM : 0 < M) (hd : 0 < d) {R : ℝ} (hr : 0 < R)
    {k : ℕ} (hk : 2 ≤ k) (ek : Even k) :
    (pairLaw (boltzTilt M hM) d).real (typical hM d R)ᶜ ≤ 2*(prefixMomentConstant k/R^k) := by
  let B := {u : Fin d → ℕ | R < |dev hM u|}
  have hs : (typical hM d R)ᶜ ⊆ (B ×ˢ Set.univ) ∪ (Set.univ ×ˢ B) := by
    intro v hv
    by_cases h : |dev hM v.1| ≤ R
    · exact Or.inr ⟨Set.mem_univ _,lt_of_not_ge (fun h' => hv ⟨h,h'⟩)⟩
    exact Or.inl ⟨lt_of_not_ge h,Set.mem_univ _⟩
  apply (measureReal_mono hs).trans
  apply (measureReal_union_le _ _).trans
  rw [pairLaw,measureReal_prod_prod,measureReal_prod_prod,probReal_univ,mul_one,one_mul,two_mul]
  exact add_le_add (dev_tail hM hd hr hk ek) (dev_tail hM hd hr hk ek)

#print axioms atypical_price
end KiwiLean.R007.Switch.Low
