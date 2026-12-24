import KiwiLean.R404.Dec23NolinOneScalePhysical
import Mathlib.Analysis.Complex.ExponentialBounds
/-! Remove the independent off-critical exponential prior. Nolin (3.1)
is the *actual* first failing integer square, not a rescaled proxy.
The only crossing estimate here is (7.22) at that one scale, demanded
just near criticality. The Kesten product is used only on its upper
side. There is no lower characteristic product, off-critical RSW,
off-critical regularity of L, or exponential inequality in the inputs. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm Clock

theorem near_seed_of_upper_product {T:ℝ→Set Site} {C d:ℝ} (disk:DiskInput T C d)
    {u A:ℝ}(up:0<u)(Ap:0<A) {L:Icc (0:ℝ) 1→ℕ}
    (prod:∀p:Icc (0:ℝ) 1,p≠critical → |(p:ℝ)-(critical:ℝ)|≤u →
       |(p:ℝ)-(critical:ℝ)| *(L p:ℝ)^2*weight critical alternatingFour 0 (L p)≤A)
    (test:∀p:Icc (0:ℝ) 1,p≠critical → |(p:ℝ)-(critical:ℝ)|≤u →
        0<L p ∧ easyCross (minority p) (L p)≤1/1000) : NearEasySeed := by
  let L' (p:Icc (0:ℝ) 1):ℕ:=if |(p:ℝ)-(critical:ℝ)|≤u then L p else 0
  have raw:ProductUpper L' u A := by
    refine ⟨up,Ap,?_,0,?_⟩
    · intro p pc gap
      simpa only [L',ite_eq_left gap] using prod p pc gap
    · intro p gap
      change (if |(p:ℝ)-(critical:ℝ)|≤u then L p else 0)≤0
      simp only [ite_eq_right (not_le_of_gt gap),le_rfl]
  obtain ⟨K,Kp,H⟩:=upper_characteristic_length disk raw
  refine ⟨u,K+1,up,by linarith,?_⟩
  intro p pc near
  obtain ⟨np,small⟩:=test p pc near
  have len: (L p:ℝ)≤K*referenceRadius p:=by
    have l:=H p pc
    have e:L' p=L p:=ite_eq_left near
    rw [e,show (critical:ℝ)=1/2 from rfl] at l
    exact l
  have radius:=referenceRadius_ge_one p (fun eq=>pc (Subtype.ext eq))
  refine ⟨L p,np,by linarith only [len,radius],?_⟩
  have estimate:81*(1/1000:ℝ)≤exp (-1):=by
    rw [exp_neg,←one_div]
    apply (le_div_iff₀ (exp_pos 1)).mpr
    linarith only [Real.exp_one_lt_three]
  exact (mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ)≤81)).trans estimate

/-- Literal Nolin (7.22) and the upper side of (7.13)/(Kesten 4.5),
at the same raw crossing length and in just one punctured neighborhood. -/
theorem outside_from_nolin_square_seed {T:ℝ→Set Site}{C d ε u A:ℝ} (disk:DiskInput T C d)
    (up:0<u)(Ap:0<A)
    (prod:∀p:Icc (0:ℝ) 1,p≠critical → |(p:ℝ)-(critical:ℝ)|≤u →
       |(p:ℝ)-(critical:ℝ)| *(crossingLength ε p:ℝ)^2*
       weight critical alternatingFour 0 (crossingLength ε p)≤A)
    (test:∀p:Icc (0:ℝ) 1,p≠critical → |(p:ℝ)-(critical:ℝ)|≤u →
        easyCross (minority p) (crossingLength ε p)≤1/1000) : OffCriticalCrossingDecay :=
  outside_decay_from_one_measured_scale (near_seed_of_upper_product disk up Ap prod
    (fun p pc near=>⟨crossingLength_pos ε p,test p pc near⟩))

#print axioms near_seed_of_upper_product
#print axioms outside_from_nolin_square_seed
end KiwiLean.R404.Triangular.Nolin