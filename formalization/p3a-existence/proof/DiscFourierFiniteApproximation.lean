import DiscSignedFourierSlice

namespace KiwiLean.P3a
open MeasureTheory AddCircle Filter
open scoped BigOperators Topology

theorem finite_disc_fourier_approximation {L : ℂ→ℂ} {b : ℕ→ℂ}
    (hb : DiscSeries L b) (hb₀ : b 0=0) (r : ℝ) (hr : 0≤r) (hr1 : r<1)
    (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ n≥N, ∀ t : AddCircle (1:ℝ),
      |(∑ k∈Finset.Icc 1 n,fourierPair k (b k * (r:ℂ)^k) t).re-
        (L ((r:ℂ)*fourier 1 t)).re|≤ε := by
  classical
  let a (n : ℕ) := b n*(r:ℂ)^n
  let p (n : ℕ) := fourierPair (T:=1) n (a n)
  have hpa : Summable (fun n => ‖p n‖) :=
    ((hb (r:ℂ) (by rwa [Complex.norm_real,Real.norm_of_nonneg hr])).1).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => fourierPair_bound n (a n))
  let f : C(AddCircle (1:ℝ),ℂ) := ∑' n,p n
  have hfSum : HasSum p f := hpa.of_norm.hasSum
  have hfe (t : AddCircle (1:ℝ)) : f t = ((L ((r:ℂ)*fourier 1 t)).re:ℂ) := by
    have H := (ContinuousMap.evalCLM ℂ t).hasSum hfSum
    let z := (r:ℂ)*fourier 1 t
    have hzr : ‖z‖=r := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,fourier_apply,Circle.norm_coe,mul_one]
    have K := (Complex.ofRealCLM.comp Complex.reCLM).hasSum (hb z (hzr.symm ▸ hr1)).2
    have E (n : ℕ) : p n t = ((b n*z^n).re:ℂ) := by
      change fourierPair n (a n) t = _
      rw [fourierPair_eval]
      congr 2
      rw [show z=(r:ℂ)*fourier 1 t from rfl, mul_pow,←mul_assoc]
    change HasSum (fun n => p n t) (f t) at H
    simp_rw [E] at H
    exact H.unique K
  have ht := hfSum.tendsto_sum_nat
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht ε hε
  refine ⟨N,?_⟩
  intro n hn t
  have H := hN (n+1) (by omega)
  rw [dist_eq_norm] at H
  have Hp (k : ℕ) (hk : k∈Finset.range (n+1)) (h : k∉Finset.Icc 1 n) : p k=0 := by
    have Hk : k=0 := by simp only [Finset.mem_range,Finset.mem_Icc] at hk h; omega
    subst k
    ext t
    change fourierPair 0 (a 0) t = 0
    rw [fourierPair_eval]
    simp [a,hb₀]
  have HS : (∑ k∈Finset.Icc 1 n,p k) = ∑ k∈Finset.range (n+1),p k :=
    Finset.sum_subset (fun k h => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp h).2)) Hp
  rw [←HS] at H
  have Ht := (ContinuousMap.norm_coe_le_norm ((∑ k∈Finset.Icc 1 n,p k)-f) t).trans H.le
  rw [ContinuousMap.sub_apply,ContinuousMap.sum_apply,hfe] at Ht
  exact (Complex.abs_re_le_norm _).trans Ht

#print axioms finite_disc_fourier_approximation
end KiwiLean.P3a
