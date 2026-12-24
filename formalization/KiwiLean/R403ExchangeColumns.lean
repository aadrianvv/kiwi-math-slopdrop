import KiwiLean.R403Sections

/-!
# R403: extracting columns of the global exchange without a measurable selection

Instead of choosing the fibre maps V_s simultaneously, apply (4) on the
full section space. The initial spectral column a(s) = A_s Jv already has
finite mass, so V a makes sense globally. Commutation with scalar packet
multipliers proves that this is precisely the column needed by §5.
-/

open Filter MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Trace

variable {L F H : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {j u : F →L[ℂ] H} {J U : Sections L F →L[ℂ] Sections L H}
    {a d : L → H →L[ℂ] H} {A D V : Sections L H →L[ℂ] Sections L H}

local notation "adj" => ContinuousLinearMap.adjoint

/-- Scalar packet multipliers commute with the exchange. -/
def Local (V : Sections L H →L[ℂ] Sections L H) : Prop :=
  ∀ (X : Sections L H →L[ℂ] Sections L H) (φ : 𝓢(L, ℂ)), Scalar X φ → Commute X V

/-- Restrict V to the invariant space using inclusion J and phase U. -/
def compress (J U : Sections L F →L[ℂ] Sections L H)
    (V : Sections L H →L[ℂ] Sections L H) : Sections L F →L[ℂ] Sections L F :=
  adj U ∘L V ∘L J

lemma star_compress :
    star (compress J U V) = compress U J (star V) := by
  simp only [compress, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
  rfl

lemma compression_column (hJ : Acts J (fun _ ↦ j)) (hU : Acts U (fun _ ↦ u))
    (hA : Acts A a) (hV : V * A = V) (hloc : Local V)
    {v : F} (hm : MemLp (fun s ↦ a s (j v)) 2) :
    Column (compress J U V) v (adj U (V (hm.toLp _))) := by
  intro φ
  obtain ⟨X, hX⟩ := scalar_exists H (𝓕⁻ φ)
  let f : Sections L F := 𝓕⁻ (packet φ v)
  let z : Sections L H := hm.toLp _
  have hx : A (J f) = X z := by
    apply Lp.ext
    have hf : ∀ᵐ s, f s = 𝓕⁻ φ s • v := packet_inv_ae φ v
    have hz : ∀ᵐ s, z s = a s (j v) := hm.coeFn_toLp
    filter_upwards [hA (J f), hJ f, hX z, hf, hz] with s h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₂, h₃, h₄, h₅, map_smul]
  have hv : V (J f) = X (V z) := by
    calc
      _ = (V * A) (J f) := by rw [hV]
      _ = V (X z) := by rw [mul_apply_eq_comp, hx]
      _ = _ := by rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, (hloc X _ hX).eq]
  change ∀ᵐ s, adj U (V (J f)) s = 𝓕⁻ φ s • adj U (V z) s
  rw [hv]
  have hu := hU.adjoint_of_const
  filter_upwards [hu (X (V z)), hu (V z), hX (V z)] with s h₁ h₂ h₃
  simp only [h₁, h₂, h₃, map_smul]

omit [CompleteSpace F] [CompleteSpace H] in
lemma fixed_column (hA : Acts A a) (hi : ∀ s, a s * a s = a s)
    {x : H} (hm : MemLp (fun s ↦ a s x) 2) : A (hm.toLp _) = hm.toLp _ := by
  apply Lp.ext
  filter_upwards [hA (hm.toLp _), hm.coeFn_toLp] with s h₁ h₂
  simp only [h₁, h₂]
  rw [← mul_apply_eq_comp, hi]

lemma compression_norm (hU : Acts U (fun _ ↦ u)) (hD : Acts D d)
    (hlev : ∀ s x, u (adj u (d s x)) = d s x)
    (h₁ : star V * V = A) (h₂ : D * V = V)
    {z : Sections L H} (hz : A z = z) :
    ‖adj U (V z)‖ = ‖z‖ := by
  have he : D (V z) = V z := by rw [← mul_apply_eq_comp, h₂]
  have hf : U (adj U (V z)) = V z := by
    apply Lp.ext
    have hd := hD (V z)
    rw [he] at hd
    filter_upwards [hU (adj U (V z)), hU.adjoint_of_const (V z), hd] with s h₃ h₄ h₅
    rw [h₃, h₄]
    exact (by rw [h₅, hlev])
  have hin : ⟪adj U (V z), adj U (V z)⟫ = ⟪z, z⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_right, hf,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, h₁, hz]
  have hsq := congrArg RCLike.re hin
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Equation (5) for the initial and final spectral columns of a single
*global* exchange. We never assume a measurable family of polar factors. -/
theorem global_trace (hJ : Acts J (fun _ ↦ j)) (hU : Acts U (fun _ ↦ u))
    (hA : Acts A a) (hD : Acts D d)
    (hja : ∀ s x, j (adj j (a s x)) = a s x)
    (hud : ∀ s x, u (adj u (d s x)) = d s x)
    (ha : ∀ s, IsStarProjection (a s)) (hd : ∀ s, IsStarProjection (d s))
    (h₁ : star V * V = A) (h₂ : V * star V = D)
    (hloc : Local V) (hstar : Local (star V))
    {v : F} (C : Covariance (compress J U V) v)
    (hm : MemLp (fun s ↦ a s (j v)) 2) (hn : MemLp (fun s ↦ d s (u v)) 2) :
    ∫⁻ s, ENNReal.ofReal (‖a s (j v)‖ ^ 2) = ∫⁻ s, ENNReal.ofReal (‖d s (u v)‖ ^ 2) := by
  have h₃ : star (star V) * star V = D := by rw [star_star, h₂]
  have h₄ : star V * star (star V) = A := by rw [star_star, h₁]
  have hv := fixed_by_final (hA.projection ha) h₁ h₂
  have hv' := fixed_by_final (hD.projection hd) h₃ h₄
  have ha' : V * A = V := by
    simpa only [star_mul, star_star, (hA.projection ha).isSelfAdjoint.star_eq]
      using congrArg star hv'
  have hd' : star V * D = star V := by
    simpa only [star_mul, (hD.projection hd).isSelfAdjoint.star_eq]
      using congrArg star hv
  have h := compression_column hJ hU hA ha' hloc hm
  have h' := compression_column hU hJ hD hd' hstar hn
  rw [← star_compress] at h'
  have eq := C.trace_eq h h'
  rw [compression_norm hU hD hud h₁ hv
      (fixed_column hA (fun s ↦ (ha s).isIdempotentElem.eq) hm),
    compression_norm hJ hA hja h₃ hv'
      (fixed_column hD (fun s ↦ (hd s).isIdempotentElem.eq) hn)] at eq
  rw [energy_eq hm, energy_eq hn, eq]

#print axioms compression_column
#print axioms global_trace
end KiwiLean.R403.Trace
