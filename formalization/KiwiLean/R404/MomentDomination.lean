import KiwiLean.R404.MomentDensity

/-! # Integrable domination on the separated tuple domain -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

open Real

theorem separated_bound {K : ℝ} (k1 : 1 ≤ K) (fr : FrozenOrder K)
    {d t k : ℕ} (dp : 1 ≤ d) (dt : d ≤ t) (x : Fin k → Site)
    (sep : Pairwise fun i j => d ≤ latticeDist (x i) (x j)) (E : Set Config) :
    prob t E (Finset.univ.image x) ≤ (K*8^(5/4:ℝ)*(d:ℝ)^(-(5/4:ℝ)))^k := by
  let A := Finset.univ.image x
  have sp : Spaced A d := by
    intro i hi j hj ne
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hj
    exact sep (fun eq => ne (congrArg x eq))
  have inj : Function.Injective x := by
    intro i j eq
    by_contra ne
    have this : d ≤ latticeDist (x i) (x j) := sep ne
    rw [eq,latticeDist_self] at this
    omega
  have card : A.card = k := by rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  let h := fun _ : Site => (0:ℕ)
  have incl : E ∩ hit A t ⊆ checks A d h := fun _ m =>
    (hit_check Finset.Subset.rfl Finset.Subset.rfl (by omega : d/4 ≤ t) h m.2).1
  apply (measureReal_mono incl).trans ((checks_price k1 fr dp sp h).trans_eq _)
  simp [charge,h,card]

theorem magnify_bound {γ a : ℝ} (gp : 0 < γ) (ap : 0 < a) {i : ℕ}
    (low : 2 ≤ a*meshRadius i) :
    magnify γ i * (↑⌊a*meshRadius i⌋₊:ℝ)^(-(5/4:ℝ)) ≤
      2 * (γ+1)^2 * (a/2)^(-(5/4:ℝ)) := by
  let R := meshRadius i
  have rp : 0 < R := mesh_pos i
  have one : 1 ≤ R := by unfold R meshRadius;linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hi : scale γ i ≤ (γ+1)*R := by
    unfold scale
    linarith only [one,Nat.floor_le (mul_nonneg gp.le rp.le)]
  have lo : a/2*R ≤ (↑⌊a*R⌋₊:ℝ) := by
    change 2 ≤ a*R at low
    linarith only [low,Nat.lt_floor_add_one (a*R)]
  have mult := rpow_le_rpow_of_nonpos (by positivity) lo (by norm_num : -(5/4:ℝ) ≤ 0)
  rw [magnify]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (scale_pos γ i).le hi 2)
    (factor_pos i).le) mult (by positivity) (mul_nonneg (factor_pos i).le (by positivity))).trans_eq
  change 2*R^(-(3/4:ℝ))*((γ+1)*R)^2*(a/2*R)^(-(5/4:ℝ)) = _
  have eq : R^(-(3/4:ℝ))*R^2*R^(-(5/4:ℝ)) = 1 := by
    rw [← rpow_two,← rpow_add rp,← rpow_add rp,show (-(3/4)+2+ -(5/4):ℝ)=0 by norm_num,rpow_zero]
  rw [mul_pow,mul_rpow (by positivity : 0 ≤ a/2) rp.le]
  calc
    _ = 2*(γ+1)^2*(a/2)^(-(5/4:ℝ))*(R^(-(3/4:ℝ))*R^2*R^(-(5/4:ℝ))) := by ring
    _ = _ := by rw [eq,mul_one]

theorem density_bound {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {e γ η : ℝ} (ep : 0 < e) (gp : 0 < γ) (pos : 0 < η) (D : Finset Site) (k : ℕ) :
    ∃ f : Tuple k → ℝ, Integrable f ∧ ∀ᶠ i in atTop, ∀ S B t y,
      density e γ S B D k η t i y ≤ f y := by
  obtain ⟨K,k1,fr⟩ := frozen_order dp order
  let a := min η e
  have ap : 0 < a := lt_min pos ep
  let C := (K*8^(5/4:ℝ))*(2*(γ+1)^2*(a/2)^(-(5/4:ℝ)))
  have cp : 0 < C := by have := zero_lt_one.trans_le k1;unfold C;positivity
  refine ⟨(domain D k).indicator (fun _ => C^k),
    (integrable_indicator_iff (domain_meas D k)).mpr (integrableOn_const (domain_finite D k)
      (by finiteness)),?_⟩
  filter_upwards [mesh_big.eventually (eventually_ge_atTop (2/a))] with i big
  intro S B t y
  rw [density_eq]
  split
  case isFalse => exact indicator_nonneg (fun _ _ => by positivity) _
  next h =>
    rw [indicator_of_mem h.1]
    let R := meshRadius i
    have rp : 0 < R := mesh_pos i
    have low : 2 ≤ a*R := by rw [mul_comm];exact (div_le_iff₀ ap).mp big
    have dp' : 1 ≤ ⌊a*R⌋₊ := Nat.le_floor (by norm_num;linarith)
    have dt : ⌊a*R⌋₊ ≤ microRadius e R :=
      (Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_right _ _) rp.le)).trans (le_max_right _ _)
    have dy : ⌊a*R⌋₊ ≤ ⌊η*R⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left _ _) rp.le)
    have sep : Pairwise fun j l => ⌊a*R⌋₊ ≤ latticeDist (points γ i y j) (points γ i y l) :=
      fun _ _ ne => dy.trans (h.2 ne).le
    apply (mul_le_mul_of_nonneg_left (separated_bound k1 fr dp' dt _ sep _)
      (pow_nonneg (magnify_pos γ i).le k)).trans
    rw [← mul_pow,mul_left_comm]
    have kp := zero_lt_one.trans_le k1
    have mp := magnify_pos γ i
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (magnify_bound gp ap low) (by positivity)) k

#print axioms density_bound
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
