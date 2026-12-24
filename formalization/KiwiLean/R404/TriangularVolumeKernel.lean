import KiwiLean.R404.VolumeFunctionalGraphSum
import KiwiLean.R404.TriangularArmProbabilityBounds

/-! R404 VOLUME: square-summability of the actual normalized
lattice kernel is controlled by the verified radial layer count.
Cauchy-Schwarz supplies the degree-one and degree-two local
elimination bounds, with the exact natural radius scale. -/

noncomputable section

open Set Finset
open scoped ENNReal Classical Real BigOperators

namespace KiwiLean.R404.Triangular

instance originBoxFintype (M : ℕ) : Fintype (boxAround 0 M) := (finite_boxAround 0 M).fintype

def volumeKernel (M : ℕ) (x y : boxAround 0 M) : ℝ :=
  (M : ℝ)^armExponent * (1+(latticeDist x.val y.val : ℝ))^(-armExponent)

theorem volumeKernel_nonneg (M : ℕ) (x y : boxAround 0 M) : 0 ≤ volumeKernel M x y := by
  unfold volumeKernel
  positivity

theorem volumeKernel_symm (M : ℕ) (x y : boxAround 0 M) : volumeKernel M x y = volumeKernel M y x := by
  unfold volumeKernel
  rw [latticeDist_comm]

theorem sum_boxAround_subtype (M : ℕ) (f : Site → ℝ) :
    (∑ y : boxAround 0 M, f y.val) = ∑ y ∈ (finite_boxAround 0 M).toFinset, f y := by
  let B := (finite_boxAround 0 M).toFinset
  let e : (boxAround 0 M : Set Site) ≃ (B : Type) :=
    Equiv.subtypeEquivRight (fun y => (Set.Finite.mem_toFinset (finite_boxAround 0 M) (a := y)).symm)
  calc
    _ = ∑ y : (B : Type), f y.val := (e.symm.sum_comp (fun y => f y.val)).symm
    _ = _ := Finset.sum_attach B f

theorem originBox_card_le (M : ℕ) (hM : 0 < M) :
    (Fintype.card (boxAround 0 M) : ℝ) ≤ 9 * (M : ℝ)^2 := by
  rw [Set.fintypeCard_eq_ncard,ncard_boxAround]
  have hM' : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  push_cast
  nlinarith [sq_nonneg ((M : ℝ)-1)]

theorem volumeKernel_sq_sum_le (M : ℕ) (hM : 0 < M) (x : boxAround 0 M) :
    (∑ y : boxAround 0 M, volumeKernel M x y ^ 2) ≤ 72 * (M : ℝ)^2 := by
  let a := armExponent
  let B := (finite_boxAround 0 M).toFinset
  have ha : 0 ≤ a := by norm_num [a,armExponent]
  have ha' : 0 ≤ 2-2*a := by norm_num [a,armExponent]
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hDist (y : Site) (hy : y ∈ B) : latticeDist x.val y ≤ 2*M := by
    have hy' : latticeDist 0 y ≤ M := (Set.Finite.mem_toFinset (finite_boxAround 0 M)).mp hy
    have hx : latticeDist x.val 0 ≤ M := by rw [latticeDist_comm]; exact x.property
    exact (latticeDist_triangle x.val 0 y).trans (by omega)
  have fSq (z : ℝ) (hz : 0 ≤ z) (b : ℝ) : (z^b)^2 = z^(2*b) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hz]
    push_cast
    ring_nf
  have hQ (y : boxAround 0 M) : volumeKernel M x y ^ 2 =
      (M : ℝ)^(2*a) * (1+(latticeDist x.val y.val : ℝ))^(-(2*a)) := by
    unfold volumeKernel
    rw [mul_pow,fSq _ (by positivity),fSq _ (by positivity)]
    congr 2
    exact mul_neg _ _
  calc
    _ = (M : ℝ)^(2*a) * (∑ y : boxAround 0 M, (1+(latticeDist x.val y.val : ℝ))^(-(2*a))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => hQ y
    _ = (M : ℝ)^(2*a) * (∑ y ∈ B, (1+(latticeDist x.val y : ℝ))^(-(2*a))) := by
      rw [sum_boxAround_subtype M (fun y => (1+(latticeDist x.val y : ℝ))^(-(2*a)))]
    _ ≤ (M : ℝ)^(2*a) * (8 * (((2*M : ℕ) : ℝ) + 1)^(2-2*a)) :=
      mul_le_mul_of_nonneg_left (lattice_decay_sum_le B x.val (2*M) hDist) (by positivity)
    _ ≤ (M : ℝ)^(2*a) * (8*((3 : ℝ)*(M : ℝ))^(2-2*a)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hM₁ : 1 ≤ (M : ℝ) := by exact_mod_cast hM
      have h' : (↑(2*M : ℕ) : ℝ)+1 ≤ 3*(M : ℝ) := by push_cast; linarith
      exact Real.rpow_le_rpow (by positivity) h' ha'
    _ = 8 * (3 : ℝ)^(2-2*a) * (M : ℝ)^2 := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hM'.le]
      calc
        _ = 8 * (3 : ℝ)^(2-2*a) * ((M : ℝ)^(2*a) * (M : ℝ)^(2-2*a)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hM',show 2*a+(2-2*a) = 2 by ring,Real.rpow_two]
    _ ≤ _ := by
      have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (show 2-2*a ≤ 2 by linarith)
      rw [Real.rpow_two] at hh
      have h3 : 8*(3 : ℝ)^(2-2*a) ≤ 72 := by linarith
      exact mul_le_mul_of_nonneg_right h3 (by positivity)

theorem volumeKernel_localSummation (M : ℕ) (hM : 0 < M) :
    VolumeGraph.LocalSummation (volumeKernel M) (72*(M : ℝ)^2) := by
  refine ⟨volumeKernel_nonneg M,volumeKernel_symm M,?_,?_,?_⟩
  · exact (originBox_card_le M hM).trans (by nlinarith [sq_nonneg (M : ℝ)])
  · intro x
    have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (boxAround 0 M))
      (volumeKernel M x) (1 : boxAround 0 M → ℝ)
    have hC : (∑ y : boxAround 0 M, (1 : ℝ)^2) ≤ 72*(M : ℝ)^2 := by
      simpa using (originBox_card_le M hM).trans (show 9*(M : ℝ)^2 ≤ _ by gcongr; norm_num)
    apply le_of_sq_le_sq _ (by positivity)
    simpa only [Pi.one_apply,mul_one,pow_two] using (h.trans
      (mul_le_mul (volumeKernel_sq_sum_le M hM x) hC (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
  · intro x z
    have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (boxAround 0 M))
      (volumeKernel M x) (volumeKernel M z)
    apply le_of_sq_le_sq _ (by positivity)
    simpa only [pow_two] using h.trans (mul_le_mul (volumeKernel_sq_sum_le M hM x) (volumeKernel_sq_sum_le M hM z)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

#print axioms volumeKernel_sq_sum_le
#print axioms volumeKernel_localSummation

end KiwiLean.R404.Triangular
