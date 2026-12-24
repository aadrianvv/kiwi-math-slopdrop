import KiwiLean.R404.Dec24GPSPivotalWindowCore
import KiwiLean.R404.TriangularMultipointFourPower

/-! The exact original moving-bias multipoint window proof, independently applicable to any checked pivotal-bound provider. -/
namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm MeasureTheory Set Real Filter
open scoped Topology
noncomputable section

variable {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam b₀ E K : ℝ}

theorem Window.multipoint (H : Window E K) (he : 0 < E)
    (f : σ → NearCriticalMultipointPath z o lam) (hb₀ : 0 < b₀) :
    ∃ r ∈ Ioc (0:ℝ) b₀, MultipointFourPower f r K := by
  let L := |lam|+1
  let v := (E/L)^(4/3:ℝ)
  have lp : 0 < L := by unfold L; positivity
  have vp : 0 < v := Real.rpow_pos_of_pos (div_pos he lp) _
  have cost : L*v^(3/4:ℝ) = E := by
    unfold v
    rw [← Real.rpow_mul (div_pos he lp).le,show (4:ℝ)/3*(3/4)=1 by norm_num,
      Real.rpow_one,mul_div_cancel₀ _ lp.ne']
  refine ⟨min b₀ (v/4),⟨lt_min hb₀ (by positivity),min_le_left _ _⟩,?_⟩
  intro j b _ small
  have bv : 2*b ≤ v := by linarith only [small,min_le_right b₀ (v/4)]
  filter_upwards [(f j).parameter_window_eventually,eventually_gt_atTop (0:ℝ)]
    with R window rp
  intro p hp x k hk height
  have close := Pivotal.closer (p := (f j).p R) (q := p) ⟨hp.1.le,hp.2.le⟩
  have cut : (k:ℝ) ≤ v*R := height.trans ((mul_assoc 2 b R).symm.trans_le
    (mul_le_mul_of_nonneg_right bv rp.le))
  refine (four_prob_le_origin p x k).trans (H k hk p ?_)
  calc
    _ ≤ L*R^(-(3/4:ℝ))*(v*R)^(3/4:ℝ) := mul_le_mul (close.trans window)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) cut (by norm_num)) (by positivity) (by positivity)
    _ = L*v^(3/4:ℝ) := by
      rw [Real.mul_rpow vp.le rp.le,Real.rpow_neg rp.le]
      have h := Real.rpow_pos_of_pos rp (3/4:ℝ)
      field_simp
    _ = E := cost

#print axioms Window.multipoint
end
end KiwiLean.R404.Triangular.Clock
