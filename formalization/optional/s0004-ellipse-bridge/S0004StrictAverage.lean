import KiwiLean.S0004.SelectedCluster
import KiwiLean.S0004.ClusterPolynomial
import S0004QuasiconcaveLimit
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Assemble the strict cluster comparison for actual finite sums of chain
volumes. The shift may depend continuously on the common compact rectangle of
endpoint samples. No polynomial, coefficient integrability, scaling limit, or
positive gap is postulated by the caller. -/
namespace KiwiLean.S0004
open Set Filter MeasureTheory Polynomial
open scoped Polynomial BigOperators Topology
noncomputable section

private lemma continuous_coeff_product {f g : ℝ → ℝ[X]}
    (hf : ∀j, Continuous (fun x => (f x).coeff j)) (hg : ∀j, Continuous (fun x => (g x).coeff j)) (j:ℕ) :
    Continuous (fun x => (f x*g x).coeff j) := by
  simp_rw [coeff_mul]
  exact continuous_finsetSum _ (fun i _ => (hf i.1).mul (hg i.2))

lemma continuous_shifted_coeff (P : ℝ[X]) (δ : ℝ) (j : ℕ) :
    Continuous (fun x : ℝ => (P.comp (C x + C δ * X)).coeff j) := by
  let F (t : ℝ) : ℝ[X] := C t + C δ * X
  have hF (i : ℕ) : Continuous (fun x => (F x).coeff i) := by
    simp only [F,coeff_add,coeff_C]
    by_cases h : i=0 <;> simp [h] <;> fun_prop
  have hpow (n : ℕ) (i : ℕ) : Continuous (fun x => ((F x)^n).coeff i) := by
    induction n generalizing i with
    | zero => simp; exact continuous_const
    | succ n ih => simp only [pow_succ]; exact continuous_coeff_product ih hF i
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [add_comp,coeff_add]
    change Continuous ((fun x => (P.comp (C x+C δ*X)).coeff j) + fun x => (Q.comp (C x+C δ*X)).coeff j)
    exact hp.add hq
  | monomial n c => simp only [monomial_comp,coeff_C_mul]; exact continuous_const.mul (hpow n j)

/-- The nontrivial assignments on the actual finite sample set. -/
def properAssignments (k : ℕ) : Finset (Finset (Fin (k+2))) :=
  Finset.univ.filter (fun S => S.Nonempty ∧ Sᶜ.Nonempty)

lemma properAssignments_nonempty (k : ℕ) : (properAssignments k).Nonempty := by
  let i : Fin (k+2) := ⟨0,by omega⟩
  let j : Fin (k+2) := ⟨1,by omega⟩
  have ne : j≠i := by intro h; have H:=congrArg Fin.val h; change (1:ℕ)=0 at H; omega
  refine ⟨{i},Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.singleton_nonempty _,⟨j,?_⟩⟩⟩
  simpa using ne

/-- The true normalized polynomial of the surviving assignments. -/
def actualClusterPoly (k : ℕ) (a s b W : ℝ) : ℝ[X] :=
  clusterPolynomial (properAssignments k) (k+2) W
    (fun S => selectedWeight S a s b * selectedWeight Sᶜ a s b) Finset.card

lemma actualClusterPoly_nonconstant (k : ℕ) {a s b W : ℝ} (has : a<s) (hsb : s<b) (hW : 0<W) :
    0 < (actualClusterPoly k a s b W).natDegree := by
  apply clusterPolynomial_nonconstant _ (properAssignments_nonempty k) _ W hW
  · intro j _; exact mul_pos (selectedWeight_pos _ has hsb) (selectedWeight_pos _ has hsb)
  · intro j hj
    obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hj
    have H := j.card_add_card_compl
    simp only [Fintype.card_fin] at H
    exact ⟨Finset.card_pos.mpr h1,by have := Finset.card_pos.mpr h2; omega⟩

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}

def rawClusterAverage (μ : Measure Ω) (k:ℕ) (a s b B : ℝ) (U V : ClusterCeiling (k+2) Ω B) (e:ℝ) : ℝ :=
  ∑ S : Finset (Fin (k+2)), ∫ ω, selectedMass (uniformCluster k a s b e) (U.sample e ω) S *
    selectedMass (uniformCluster k a s b e) (V.sample e ω) Sᶜ ∂μ

lemma averagedCluster_eq_raw_div (μ : Measure Ω) (k:ℕ) (a s b B : ℝ) (U V : ClusterCeiling (k+2) Ω B) (e:ℝ) :
    averagedCluster μ k a s b B U V e = rawClusterAverage μ k a s b B U V e / e^k := by
  simp only [averagedCluster,rawClusterAverage,integral_div,Finset.sum_div]

variable [TopologicalSpace Ω] [BorelSpace Ω] [CompactSpace Ω]

/-- Eventual *unscaled* strict gain at distinct physical clustered positions,
obtained from the all-assignment DCT and nonconstant shifted polynomial.
The remaining geometric inputs here, evenness and quasiconcavity at actual
positions, belong to the separate conditional Steiner/mixed-volume argument. -/
theorem strict_raw_cluster_average (μ : Measure Ω) [IsFiniteMeasure μ]
    {a s b W B δ : ℝ} (has : a<s) (hsb : s<b) (hB : 0≤B) (hW : 0<W) (hδ : δ≠0)
    (hμ : μ.real univ ≠ 0) (r : Ω → ℝ) (hr : Continuous r)
    (U V : ℝ → ClusterCeiling (k+2) Ω B)
    (hu : ∀ t∈Icc (-1:ℝ) 1, ∀ ω, (U t).limit ω = r ω + δ*t)
    (hv : ∀ t∈Icc (-1:ℝ) 1, ∀ ω, (V t).limit ω = W-(r ω + δ*t))
    (hqc : ∀ᶠ e in 𝓝[>] (0:ℝ), QuasiconcaveOn ℝ (Icc (-1:ℝ) 1)
      (fun t => rawClusterAverage μ k a s b B (U t) (V t) e))
    (he : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t∈Icc (-1:ℝ) 1,
      rawClusterAverage μ k a s b B (U (-t)) (V (-t)) e = rawClusterAverage μ k a s b B (U t) (V t) e) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), rawClusterAverage μ k a s b B (U 1) (V 1) e <
      rawClusterAverage μ k a s b B (U 0) (V 0) e := by
  let P := actualClusterPoly k a s b W
  let Q := shiftedAverage μ P r δ
  let J (e t : ℝ) := averagedCluster μ k a s b B (U t) (V t) e
  have hj (e t : ℝ) : J e t = rawClusterAverage μ k a s b B (U t) (V t) e / e^k :=
    averagedCluster_eq_raw_div ..
  have hnc : 0<Q.natDegree := shiftedAverage_nonconstant μ P r δ hδ hμ (actualClusterPoly_nonconstant k has hsb hW)
  have hqcJ : ∀ᶠ e in 𝓝[>] (0:ℝ), QuasiconcaveOn ℝ (Icc (-1:ℝ) 1) (J e) := by
    filter_upwards [hqc,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e hq he0
    simp_rw [show J e = (fun z : ℝ => z/e^k) ∘ (fun t => rawClusterAverage μ k a s b B (U t) (V t) e) by funext t; exact hj e t]
    exact QuasiconcaveOn.monotone_comp (fun _ _ h => div_le_div_of_nonneg_right h (pow_pos he0 k).le) hq
  have heJ : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t∈Icc (-1:ℝ) 1, J e (-t)=J e t :=
    he.mono (fun e H t ht => by rw [hj,hj,H t ht])
  have hi (j : ℕ) : Integrable (fun ω => (P.comp (C (r ω)+C δ*X)).coeff j) μ :=
    ((continuous_shifted_coeff P δ j).comp hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have lim (t : ℝ) (ht : t∈Icc (-1:ℝ) 1) : Tendsto (fun e => J e t) (𝓝[>] (0:ℝ)) (𝓝 (Q.eval t)) := by
    have H := tendsto_averagedCluster μ has hsb hB (U t) (V t)
    have heq : (∑ S ∈ properAssignments k, ∫ ω, selectedWeight S a s b * (U t).limit ω^S.card *
      (selectedWeight Sᶜ a s b * (V t).limit ω^Sᶜ.card) ∂μ) = Q.eval t := by
      rw [eval_shiftedAverage μ P r δ hδ (fun j _ => hi j) t]
      simp only [P,actualClusterPoly,clusterPolynomial_eval]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro S _
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro ω
        dsimp only
        rw [hu t ht ω,hv t ht ω,Finset.card_compl,Fintype.card_fin]
        ring
      · intro S _
        apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
        fun_prop
    exact heq ▸ H
  have H := eventually_strict_comparison_of_cluster J Q hnc hqcJ heJ lim
  filter_upwards [H,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e hh he0
  rw [hj,hj] at hh
  exact (div_lt_div_iff_of_pos_right (pow_pos he0 k)).mp hh

#print axioms strict_raw_cluster_average
end
end KiwiLean.S0004
