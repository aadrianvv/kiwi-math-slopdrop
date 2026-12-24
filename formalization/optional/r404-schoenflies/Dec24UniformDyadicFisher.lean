import KiwiLean.R404.Dec24FixedShellBound
import KiwiLean.R404.Dec24ActualTerminalDifference
import KiwiLean.R404.TriangularActualShellEq9
import KiwiLean.R404.Dec24SchoenfliesLatticeFace

/-! Simultaneous dyadic Fourier bounds for the literal near-critical
shells. Microscopic radii 1 and 2 have finite support; all other dyadic
radii are exactly 4s for a positive integer s. The outer-face premise
is now discharged natively. The remaining stated ordinary percolation
inputs and vertical-band crosscut lemma are kept explicit. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Real Topology
namespace KiwiLean.R404.Triangular
open RectangleCrossing

def UniformOrdinaryFisher (p : ℝ → Set.Icc (0:ℝ) 1) : Prop :=
  ∃ (t₀ : ℕ) (K k cShield c₀ c₁ c₂ c₃ ε : ℝ),
    20≤t₀ ∧ 0≤K ∧ 0<k ∧ 0<cShield ∧ 0<ε ∧ 0<c₀ ∧ c₀≤1 ∧ 0<c₁ ∧ 0<c₂ ∧ 0<c₃ ∧
    ∀ᶠ R in atTop, ε≤((p R):ℝ) ∧ ε≤1-(p R:ℝ) ∧
      ∀ s:ℕ, 0<s → ((4*s:ℕ):ℝ)≤R → FisherPublishedInputs s t₀ (p R) K k cShield c₀ c₁ c₂ c₃

def UniformActualDyadicBounds (p : ℝ → Set.Icc (0:ℝ) 1) : Prop :=
  ∀ (j : ℕ) (D : ℝ), 0≤D → ∃ C U : ℝ, 0≤C ∧ 0≤U ∧
    ∀ᶠ R in atTop, ∀ N:ℕ, (2:ℝ)^N≤R → R<(2:ℝ)^(N+1) → ∀ n:ℕ, 2≤n →
      (∀ k<N, |diff j (shellMass (p R) ((2:ℝ)^k)) n| ≤
        C*((2:ℝ)^k)^(-(armExponent+volumeExponent*(1+(j:ℝ)))) *
          min 1 ((((2:ℝ)^k)^volumeExponent/(n:ℝ))^D)) ∧
      |diff j (lastShellMass (p R) ((2:ℝ)^N)) n| ≤ U*((2:ℝ)^N)^(-(armExponent+volumeExponent*(1+(j:ℝ))))

private theorem dyadic_as_four {k : ℕ} (hk : 2≤k) :
    ((4*(2^(k-2):ℕ):ℕ):ℝ) = (2:ℝ)^k := by
  have E : 4*(2^(k-2):ℕ) = 2^k := by
    change 2^2*2^(k-2)=2^k
    rw [←pow_add]; congr 1; omega
  exact_mod_cast E

theorem uniform_actual_dyadic_of_ordinary (p : ℝ → Set.Icc (0:ℝ) 1)
    (H : UniformOrdinaryFisher p) (hSides : ∀ s:ℕ, 0<s → CrosscutTwoSides s) :
    UniformActualDyadicBounds p := by
  intro j D hD
  obtain ⟨t₀,K,k,cShield,c₀,c₁,c₂,c₃,ε,ht₀,hK,hk,hShield,hε,hc₀,hc₀₁,h₁,h₂,h₃,hOrd⟩ := H
  obtain ⟨E,hE,γ,hγ,finite⟩ := exists_actual_triangular_shell_eq9_from_published ht₀ hK hk hShield hε hc₀ hc₀₁ h₁ h₂ h₃ SchoenfliesGraph.simpleOuterFaceBoundary_native
  obtain ⟨Etop,hEtop,γtop,hγtop,terminal⟩ := exists_actual_triangular_terminal_diff_from_published ht₀ hK hk hShield hε hc₀ hc₀₁ h₁ h₂ h₃ SchoenfliesGraph.simpleOuterFaceBoundary_native
  obtain ⟨C0,hC0,small0⟩ := fixed_shell_uniform_power (r:=1) (by norm_num) j hD
  obtain ⟨C1,hC1,small1⟩ := fixed_shell_uniform_power (r:=2) (by norm_num) j hD
  let m := max 1 ⌈D*((j+2:ℕ):ℝ)⌉₊
  have hm : 0<m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hmD : D*((j+2:ℕ):ℝ) ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (1:ℕ) ⌈D*((j+2:ℕ):ℝ)⌉₊)
  let Cbig := shellConstant j (fourierConstant volumeExponent γ j * E)
    (fourierConstant volumeExponent γ (j+1) * E) (localShellMomentConstant K m)
  let C := max Cbig (max C0 C1)
  let U := fourierConstant volumeExponent γtop j*Etop
  have hC : 0≤C := hC0.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hU : 0≤U := mul_nonneg (fourierConstant_pos volumeExponent_pos hγtop j).le hEtop
  refine ⟨C,U,hC,hU,?_⟩
  filter_upwards [hOrd,eventually_ge_atTop (4:ℝ)] with R hR h4
  obtain ⟨hp,hp',hdata⟩ := hR
  intro N hNR hRN n hn
  have hN : 2≤N := by
    by_contra! h
    interval_cases N <;> norm_num at hRN <;> linarith
  refine ⟨?_,?_⟩
  · intro l hl
    by_cases h0:l=0
    · subst l
      simp only [pow_zero]
      exact (small0 (p R) n hn).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_left C0 C1).trans (le_max_right Cbig _)) (Real.rpow_nonneg (by norm_num) _)) (by positivity))
    by_cases h1:l=1
    · subst l
      simp only [pow_one]
      exact (small1 (p R) n hn).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right C0 C1).trans (le_max_right Cbig _)) (Real.rpow_nonneg (by norm_num) _)) (by positivity))
    have hl2 : 2≤l := by omega
    let a : ℕ := 2^(l-2)
    have ha : 0<a := by positivity
    have E4 : ((4*a:ℕ):ℝ) = (2:ℝ)^l := dyadic_as_four hl2
    have hScale : ((4*a:ℕ):ℝ)≤R := by
      rw [E4]; exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hl.le).trans hNR
    have F := finite ha (hSides a ha) (p R) hp hp' (hdata a ha hScale) j m n D hm (by omega) hD hmD
    change |diff j (shellMass (p R) ((4*a:ℕ):ℝ)) n|≤ Cbig*((4*a:ℕ):ℝ)^(-(armExponent+volumeExponent*(1+j))) * _ at F
    rw [E4] at F
    exact F.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
  · let a : ℕ := 2^(N-2)
    have ha : 0<a := by positivity
    have E4 : ((4*a:ℕ):ℝ) = (2:ℝ)^N := dyadic_as_four hN
    have hScale : ((4*a:ℕ):ℝ)≤R := by rwa [E4]
    have F := terminal ha (hSides a ha) (p R) hp hp' (hdata a ha hScale) j n
    change |diff j (lastShellMass (p R) ((4*a:ℕ):ℝ)) n|≤ U*((4*a:ℕ):ℝ)^(-(armExponent+volumeExponent*(1+j))) at F
    rwa [E4] at F

#print axioms uniform_actual_dyadic_of_ordinary
end KiwiLean.R404.Triangular
end
