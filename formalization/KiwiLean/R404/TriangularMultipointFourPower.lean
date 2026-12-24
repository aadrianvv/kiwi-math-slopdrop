import KiwiLean.R404.TriangularFourInduction
import KiwiLean.R404.TriangularMultiToGrowth

/-!
# Multipoint windows requiring only the literal four-arm box test

A common small radius absorbs the cubic coefficient in the annular
three-arm estimate. Both reflected open intervals are covered, even
for paths that cross the critical parameter infinitely often.
-/

namespace KiwiLean.R404.Triangular

open KiwiLean.R398.Arm Filter MeasureTheory Set Real
open scoped ENNReal NNReal Topology
noncomputable section

variable {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
  {f : σ → NearCriticalMultipointPath z o lam} {b₀ c η K M D : ℝ}

def MultipointFourPower (f : σ → NearCriticalMultipointPath z o lam) (b₀ K : ℝ) : Prop :=
  ∀ j b, 0<b → b<2*b₀ → ∀ᶠ R in atTop,
    ∀ q : Icc (0:ℝ) 1, (q:ℝ) ∈ Pivotal.paramSpan ((f j).p R) →
      Pivotal.FourPower q (b*R) K

def ReflectedMultiPower (f : σ → NearCriticalMultipointPath z o lam) (b₀ K : ℝ) : Prop :=
  ∀ j b, 0<b → b<2*b₀ → ∀ᶠ R in atTop,
    ∀ q : Icc (0:ℝ) 1, (q:ℝ) ∈ Pivotal.paramSpan (unitInterval.symm ((f j).p R)) →
      Pivotal.MultiPower q (b*R) K

theorem MultipointFourPower.ready (four : MultipointFourPower f b₀ K)
    (hb₀ : 0 < b₀) (hk : 1 ≤ K) (M D : ℝ) :
    ∃ d ∈ Ioc (0:ℝ) b₀, ∀ j b, 0 < b → b < 2*d → ∀ᶠ R in atTop,
      Pivotal.FourReady ((f j).p R) (b*R) K M D := by
  let L := |lam| + 1
  let H := Pivotal.tripleCoeff M D K
  let B := Pivotal.pivotalSumConstant (Pivotal.completeCoeff M D H)
  have hn := hk.trans (Pivotal.tripleCoeff_ge hk M D)
  have nn : 0 ≤ B := Pivotal.pivotalSumConstant_nonneg
    ((zero_le_one.trans hn).trans (Pivotal.completeCoeff_ge _ _ _))
  have exp : 0 < (3/4:ℝ) := by norm_num
  have lp : 0 < L := by unfold L; positivity
  let A := L*B+1
  have ap : 0 < A := by unfold A; positivity
  let v := A^(-(4/3:ℝ))
  have vp : 0 < v := Real.rpow_pos_of_pos ap _
  have decay : Tendsto (fun x : ℝ => L*x^(-(3/4:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop exp).const_mul L
  refine ⟨min b₀ (v/2),⟨lt_min hb₀ (half_pos vp),min_le_left _ _⟩,?_⟩
  intro j b hb hbd
  have small : b ≤ v := by linarith only [hbd,min_le_right b₀ (v/2)]
  have cost : L*B*b^(3/4:ℝ) ≤ 1 := by
    calc
      _ ≤ A*v^(3/4:ℝ) := mul_le_mul (by unfold A; linarith)
        (Real.rpow_le_rpow hb.le small exp.le) (by positivity) ap.le
      _ = 1 := by
        unfold v
        rw [← Real.rpow_mul ap.le,show -(4/3:ℝ)*(3/4) = -1 by norm_num,
          Real.rpow_neg_one,mul_inv_cancel₀ ap.ne']
  filter_upwards [four j b hb (by linarith only [hbd,min_le_left b₀ (v/2)]),
    (f j).parameter_window_eventually,eventually_gt_atTop (0:ℝ),
    decay.eventually (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num))]
    with R arm par hR close
  refine ⟨par.trans close.le,?_,arm⟩
  calc
    _ ≤ L*R^(-(3/4:ℝ)) * (B*(b*R)^(3/4:ℝ)) :=
      mul_le_mul_of_nonneg_right par (mul_nonneg nn (Real.rpow_nonneg (by positivity) _))
    _ = L*B*b^(3/4:ℝ) := by
      rw [Real.mul_rpow hb.le hR.le,Real.rpow_neg hR.le]
      have h := Real.rpow_pos_of_pos hR (3/4:ℝ)
      field_simp
    _ ≤ 1 := cost

theorem MultipointFourPower.both (four : MultipointFourPower f b₀ K)
    (hb₀ : 0 < b₀) (hk : 1 ≤ K) (hc : 0 < c) (hη : 0 < η) (disk : DiskPrefactor c η) :
    ∃ d ∈ Ioc (0:ℝ) b₀, ∃ H ≥ 1, MultipointMultiPower f d H ∧ ReflectedMultiPower f d H := by
  obtain ⟨M,D,env⟩ := Pivotal.criticalEnvelope_of_disk hc hη disk
  obtain ⟨d,hd,ready⟩ := four.ready hb₀ hk M D
  refine ⟨d,hd,Pivotal.tripleCoeff M D K,hk.trans (Pivotal.tripleCoeff_ge hk M D),?_,?_⟩
  · intro j b hb hbd
    filter_upwards [ready j b hb hbd] with R h
    exact h.multi env hk le_rfl
  intro j b hb hbd
  filter_upwards [ready j b hb hbd] with R h
  exact h.multi env hk (Pivotal.reflected_radius _).le

end
end KiwiLean.R404.Triangular
