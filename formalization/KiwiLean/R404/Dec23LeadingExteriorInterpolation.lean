import KiwiLean.R404.Dec23LeadingAtomTailSlope

/-! Scale-correct interpolation of an actual finite-volume tail and a
first lattice difference. The tail gains arbitrary powers in M/n;
the extra 1/M to localise a *single* atom comes entirely from the
genuine probability identity and first difference, even on an irregular law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory
open scoped ENNReal Topology

theorem leading_atom_from_slope_tail (p:Icc (0:ℝ) 1) {n k:ℕ}
    {P M D C:ℝ} (P0:0≤P) (Mp:0<M) (D0:0≤D) (C0:0≤C)
    (slope:∀j:ℕ,n≤j→|diff 1 (fullVolumeMass p) j|≤D*P/M^2)
    (tail:finiteClusterVolumeTail p n≤C*P*(M/(n:ℝ))^(2*k)):
    fullVolumeMass p n≤(1+2*D*C)*(P/M)*(M/(n:ℝ))^k:=by
  let W:ℝ:=P/M*(M/(n:ℝ))^k
  have W0:0≤W:=mul_nonneg (div_nonneg P0 Mp.le) (pow_nonneg (div_nonneg Mp.le (Nat.cast_nonneg _)) _)
  have DC:0≤2*D*C:=by positivity
  have rate:0≤D*P/M^2:=div_nonneg (mul_nonneg D0 P0) (sq_nonneg _)
  have e:(M/(n:ℝ))^(2*k)=((M/(n:ℝ))^k)^2:=by rw [Nat.mul_comm,pow_mul]
  have sq: (fullVolumeMass p n)^2≤(2*D*C)*W^2:=by
    calc _ ≤ 2*(D*P/M^2)*finiteClusterVolumeTail p n:=finite_mass_slope_square p n slope
         _ ≤ 2*(D*P/M^2)*(C*P*(M/(n:ℝ))^(2*k)):=mul_le_mul_of_nonneg_left tail (by positivity)
         _ = _:=by dsimp only [W];rw [e];ring
  have cap:2*D*C≤(1+2*D*C)^2:=by nlinarith only [sq_nonneg (2*D*C),DC]
  rw [mul_assoc (1+2*D*C)]
  change fullVolumeMass p n≤(1+2*D*C)*W
  apply (sq_le_sq₀ measureReal_nonneg (mul_nonneg (by linarith only [DC]) W0)).mp
  rw [mul_pow]
  exact sq.trans (mul_le_mul_of_nonneg_right cap (sq_nonneg _))

#print axioms leading_atom_from_slope_tail
end KiwiLean.R404.Triangular.RecordCross
end
