import KiwiLean.S0003.VertexCount
import KiwiLean.S0003.VertexLaw
import KiwiLean.S0003.FlagMeasure

/-! Conditional vertex count given any list of normals. There is
no genericity assumption on the directions. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {α : Type*} [Fintype α] {d : ℕ}

def enumerate (t : Finset α) (h : t.card = d) : Fin d ≃ t :=
  (Fintype.equivFinOfCardEq (by simpa using h : Fintype.card t = d)).symm

def contribution (F : α → Form d) (t : Finset α) : ℝ :=
  if h : t.card = d then jac (fun i => F (enumerate t h i)) else 0

def jacSum (F : α → Form d) (s : Finset α) : ℝ :=
  ∑ t ∈ s.powersetCard d, contribution F t

omit [Fintype α] in
lemma crosses_meas (F : α → Form d) {Q : Set (Coord d)} (h : IsSigmaCompact Q)
    {t : Finset α} (e : t.card = d) : MeasurableSet (crossesWindow F Q t) := by
  rw [select_rows F Q (enumerate t e)]
  exact (rows_meas _ h).preimage (Measurable.of_eval (fun _ => measurable_pi_apply _))

lemma sections_integrable {T : ℝ} (p : 0 < T) (F : α → Form d)
    {Q : Set (Coord d)} (h : IsSigmaCompact Q) (s : Finset α) :
    Integrable (fun a => sections F a Q s d) (iid α (offsetLaw T)) := by
  let inst := offset_prob p
  apply integrable_finsetSum
  intro t ht
  exact integrable_flag (crosses_meas F h (Finset.mem_powersetCard.mp ht).2) _

lemma mean_sections {T : ℝ} (p : 0 < T) (F : α → Form d)
    {Q : Set (Coord d)} (h : IsSigmaCompact Q) (w : ∀ i, ∀ x ∈ Q, |F i x| ≤ T) (s : Finset α) :
    (∫ a, sections F a Q s d ∂iid α (offsetLaw T)) =
      (1/(2*T))^d * volume.real Q * jacSum F s := by
  let inst := offset_prob p
  unfold sections jacSum
  rw [integral_finsetSum,Finset.mul_sum]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have e := (Finset.mem_powersetCard.mp ht).2
    rw [show (∫ a, flag (Q ∩ level F a t).Nonempty ∂iid α (offsetLaw T)) = _
      from integral_flag (crosses_meas F h e) _,vertex_probability p F h w (enumerate t e),
      contribution,dite_eq_left e]
    ring
  exact fun t ht => integrable_flag (crosses_meas F h (Finset.mem_powersetCard.mp ht).2) _

variable [DecidableEq α]

omit [Fintype α] in
lemma count_integrable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {F : Ω → α → Form d} {a : Ω → α → ℝ} (Q : Set (Coord d)) (s : Finset α)
    (c : ∀ i x, Continuous (fun y => F y i x)) (h : ∀ i, Continuous (fun y => a y i))
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable (fun y => count (F y) (a y) Q s) μ := by
  unfold count
  apply integrable_finsetSum
  intro t _
  exact integrable_flag (realized_open Q s t c h).measurableSet _

theorem fixed_normals {T : ℝ} (p : 0 < T) (F : α → Form d) {Q : Set (Coord d)}
    (h : IsSigmaCompact Q) (o : IsOpen Q) (c : Convex ℝ Q)
    (w : ∀ i, ∀ x ∈ Q, |F i x| ≤ T) (s : Finset α) :
    let v := (1/(2*T))^d * volume.real Q * jacSum F s
    let m := ∫ a, count F a Q s ∂iid α (offsetLaw T)
    v ≤ m ∧ m ≤ initial d s.card + v := by
  let inst := offset_prob p
  have H := (offset_absolute (α := α) p).ae_le (regular_ae F)
  have K := sections_integrable p F h s
  have L := count_integrable (F := fun _ => F) (a := id) Q s (fun _ _ => continuous_const)
    (fun i => continuous_apply i) (iid α (offsetLaw T))
  have B : ∀ᵐ a ∂iid α (offsetLaw T), sections F a Q s d ≤ count F a Q s ∧
      count F a Q s ≤ initial d s.card + sections F a Q s d := by
    filter_upwards [H] with a ha
    simpa [Coord,Module.finrank_pi] using vertex_sandwich ha o c s
  dsimp only
  rw [←mean_sections p F h w s]
  constructor
  · exact integral_mono_ae K L (B.mono (fun _ q => q.1))
  have J := integral_mono_ae L ((integrable_const (initial d s.card)).add K)
    (B.mono (fun _ q => q.2))
  simp only [Pi.add_apply] at J
  rw [integral_add (integrable_const _) K,integral_const,probReal_univ,one_smul] at J
  exact J

end Arrangement
end KiwiLean.S0003
