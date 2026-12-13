import KiwiLean.P4a.LampertiLoad
import KiwiLean.P4a.OrdinaryDet
import KiwiLean.P4a.IsonormalLaw

/-! States live in countable product spaces. Every projected two-time law
is computed for this same process, without dropping any of the noise
channels in the slow residual. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Matrix Real
open scoped RealInnerProductSpace
noncomputable section

variable {ι Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H a w t : ℝ}

def state (J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (u : ι → Causal) (s : ℝ)
    (ω : Ω) (i : ι) := J ((u i).load s) ω

theorem state_meas (J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (u : ι → Causal) (s : ℝ) :
    Measurable (state J u s) :=
  Measurable.of_eval fun i ↦ Isonormal.eval_meas J ((u i).load s)

theorem endpoints_law [Fintype ι] [DecidableEq ι]
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (u : ι → Causal) (s : ℝ) (ht : 0 ≤ t) {A : Matrix ι ι ℝ}
    (hA : (joint A).PosSemidef)
    (hn : ∀ i j, CrossKernel (u i).pulse (u j).pulse 0 ((1 : Matrix ι ι ℝ) i j))
    (hc : ∀ i j, CrossKernel (u i).pulse (u j).pulse t (A i j)) :
    HasLaw (fun ω ↦ Sum.elim (state J u s ω) (state J u (s+t) ω))
      (Finite.law (joint A)) P := by
  let v (z : ℝ) (i : ι) := (u i).load z
  have he (z : ℝ) (i j : ι) : ⟪v z i,v z j⟫ = (1 : Matrix ι ι ℝ) i j := by
    simpa only [add_zero] using Causal.inner_load (f := u i) (g := u j) le_rfl z (hn i j)
  have he' (i j : ι) : ⟪v (s+t) i,v s j⟫ = A i j :=
    Causal.inner_load (f := u i) (g := u j) ht s (hc i j)
  have hh (ω : Ω) : Sum.elim (state J u s ω) (state J u (s+t) ω) =
      fun i ↦ J (Sum.elim (v s) (v (s+t)) i) ω := by
    funext i
    cases i <;> rfl
  simp_rw [hh]
  apply Isonormal.eval_law hJ _ hA
  rintro (i|i) (j|j)
  · exact he s i j
  · exact (real_inner_comm _ _).trans (he' j i)
  · exact he' i j
  · exact he (s+t) i j

def fastState (l : ℕ → ℝ) (hl : ∀ n, 0 < l n) (i : ℕ) : Causal where
  pulse n := if n = i then impulse (l n) else fun _ ↦ 0
  meas n := by
    split
    · change Measurable (fun u ↦ impulse (l n) u)
      simp only [impulse]
      fun_prop
    exact measurable_const
  finite := by
    refine ⟨1,CrossKernel.single i ?_ ?_⟩
    · simpa only [ite_true,add_zero] using impulse_pair (hl i)
    intro n hn
    simp only [hn,ite_false]
    exact Pairing.left_zero _

def ordinaryState (h₀ : 0 < H) (h₁ : H ≤ 1/2) : ℕ → Causal :=
  fastState (ordinaryRate H) fun n ↦ h₀.trans_le (ordinaryRate_ge h₁ n)

def mixedState (h₀ : 1/2 < H) (h₁ : H < 1)
    (ha : 0 < a) (ha' : a ≤ 1) (hw : 0 < w) : ℕ ⊕ Unit → Causal
  | .inl i => fastState (rate H) (fun n ↦ zero_lt_one.trans (rate_gt_one h₁ n)) i
  | .inr _ =>
    { pulse := fun n u ↦ (√(residualVar H a w))⁻¹ *
        residualPulse a (rate H n) (amplitude H a w n) u
      meas := by intro n; unfold residualPulse response impulse; fun_prop
      finite := by
        exact ⟨1,by simpa only [white,ite_true] using
          white_orthonormal h₀ h₁ ha ha' hw ∅ (.inr ()) (.inr ())⟩ }

def mixedIndex (I : Finset ℕ) : (↥I ⊕ Unit) → ℕ ⊕ Unit := Sum.map Subtype.val id

theorem ordinary_endpoints (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H ≤ 1/2) (s : ℝ) (ht : 0 < t) (I : Finset ℕ) :
    HasLaw (fun ω ↦ Sum.elim (state J (ordinaryState h₀ h₁) s ω ∘ (Subtype.val : ↥I → ℕ))
      (state J (ordinaryState h₀ h₁) (s+t) ω ∘ (Subtype.val : ↥I → ℕ)))
      (Finite.law (joint (ordinaryProjected H t I))) P := by
  refine endpoints_law hJ (fun i : I ↦ ordinaryState h₀ h₁ i) s ht.le
    (ordinary_posDef h₀ h₁ ht I).posSemidef ?_ (ordinary_gram h₀ h₁ t I)
  rw [← ordinaryProjected_zero H I]
  exact ordinary_gram h₀ h₁ 0 I

theorem mixed_endpoints (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1) (hw : 0 < w)
    (s : ℝ) (ht : 0 < t) (I : Finset ℕ) :
    HasLaw (fun ω ↦ Sum.elim (state J (mixedState h₀ h₁ ha ha' hw) s ω ∘ mixedIndex I)
      (state J (mixedState h₀ h₁ ha ha' hw) (s+t) ω ∘ mixedIndex I))
      (Finite.law (joint (projected H a w t I))) P := by
  let u := mixedState h₀ h₁ ha ha' hw ∘ mixedIndex I
  have he (i : ↥I ⊕ Unit) : (u i).pulse = white H a w I i := by
    cases i <;> rfl
  refine endpoints_law hJ u s ht.le (projected_posDef h₀ h₁ ha ha' hw ht I).posSemidef ?_ ?_
  · simp_rw [he,← projected_zero H a w I]
    exact projected_gram h₀ h₁ ha ha' hw 0 I
  simp_rw [he]
  exact projected_gram h₀ h₁ ha ha' hw t I

#print axioms ordinary_endpoints
#print axioms mixed_endpoints
end
end KiwiLean.P4a
