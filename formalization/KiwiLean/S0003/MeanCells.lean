import KiwiLean.S0003.RandomNormals

/-! The finite-window intensity computation, before Poisson mixing. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {d : ℕ} (F : Θ → Form d)

def sampleLaw (n : ℕ) (T : ℝ) :=
  (iid (Fin n) ν).prod (iid (Fin n) (offsetLaw T))

def sampleCount (Q : Set (Coord d)) {n : ℕ} (w : (Fin n → Θ) × (Fin n → ℝ)) :=
  count (fun i => F (w.1 i)) w.2 Q Finset.univ

def meanCells (Q : Set (Coord d)) (n : ℕ) (T : ℝ) :=
  ∫ w, sampleCount F Q w ∂sampleLaw ν n T

omit [CompactSpace Θ] in
lemma sample_integrable (c : ∀ x, Continuous (fun t => F t x))
    {T : ℝ} (p : 0 < T) (Q : Set (Coord d)) (n : ℕ) :
    Integrable (fun w => sampleCount F Q w) (sampleLaw ν n T) := by
  let inst := offset_prob p
  refine count_integrable (Ω := (Fin n → Θ) × (Fin n → ℝ)) (F := fun w i => F (w.1 i))
    (a := Prod.snd) Q Finset.univ ?_ ?_ ((iid (Fin n) ν).prod (iid (Fin n) (offsetLaw T)))
  · exact fun i x => (c x).comp ((continuous_apply i).comp continuous_fst)
  exact fun i => (continuous_apply i).comp continuous_snd

theorem mean_cells_sandwich (c : ∀ x, Continuous (fun t => F t x))
    {T : ℝ} (p : 0 < T) {Q : Set (Coord d)} (h : IsSigmaCompact Q)
    (o : IsOpen Q) (b : Convex ℝ Q) (w : ∀ θ, ∀ x ∈ Q, |F θ x| ≤ T) (n : ℕ) :
    let v := (1/(2*T))^d * volume.real Q * (n.choose d * detMean ν F)
    v ≤ meanCells ν F Q n T ∧ meanCells ν F Q n T ≤ initial d n + v := by
  let inst := offset_prob p
  let s := (Finset.univ : Finset (Fin n))
  let J (θ : Fin n → Θ) := (1/(2*T))^d * volume.real Q * jacSum (fun i => F (θ i)) s
  let M (θ : Fin n → Θ) := ∫ a, count (fun i => F (θ i)) a Q s ∂iid (Fin n) (offsetLaw T)
  have L : Integrable J (iid (Fin n) ν) := (jac_integrable ν F c s).const_mul _
  have K : Integrable M (iid (Fin n) ν) := (sample_integrable ν F c p Q n).integral_prod_left
  have E : meanCells ν F Q n T = ∫ θ, M θ ∂iid (Fin n) ν :=
    integral_prod _ (sample_integrable ν F c p Q n)
  have H (θ : Fin n → Θ) : J θ ≤ M θ ∧ M θ ≤ initial d n + J θ := by
    have H := fixed_normals p (fun i => F (θ i)) h o b (fun i => w (θ i)) s
    rw [show s.card = n by simp [s]] at H
    exact H
  dsimp only
  rw [E,show (1/(2*T))^d * volume.real Q * (n.choose d * detMean ν F) =
    ∫ θ, J θ ∂iid (Fin n) ν by unfold J;rw [integral_const_mul,jac_mean ν F c];simp [s]]
  constructor
  · exact integral_mono L K (fun θ => (H θ).1)
  have B := integral_mono K ((integrable_const (initial d n)).add L) (fun θ => (H θ).2)
  simp only [Pi.add_apply] at B
  rw [integral_add (integrable_const _) L,integral_const,probReal_univ,one_smul] at B
  exact B

end Arrangement
end KiwiLean.S0003
