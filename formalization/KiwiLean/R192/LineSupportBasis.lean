module

public import KiwiLean.R192.StrictGeometricPair
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# R192 §5: a spanning line cover supplies all and only basis directions

Normalize a generator of each covering line. The span condition
forces at least the dimension many generators, and the cover
allows at most that many; the generators are therefore a basis.
For each basis member, a nonzero basis coordinate gives an open
directional neighborhood with positive measure. The membership
and norm hypotheses partition the support into unit directions
on the separate basis lines.
-/

namespace KiwiLean.R192.LineSupportBasis

open MeasureTheory Module Set Classical
open R192.StrictGeometricPair
open scoped InnerProductSpace BigOperators Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem unit_generator (L : Submodule ℝ E) (oneDimensional : finrank ℝ L = 1) :
    ∃ v : E, ‖v‖ = 1 ∧ (ℝ ∙ v) = L := by
  let _ : Nontrivial L := Module.finrank_pos_iff.mp (by rw [oneDimensional]; exact Nat.zero_lt_one)
  obtain ⟨u, uh⟩ := exists_ne (0 : L)
  have nz : (u : E) ≠ 0 := fun h => uh (Subtype.ext h)
  let v : E := ‖(u : E)‖⁻¹ • (u : E)
  have positive : 0 < ‖(u : E)‖ := norm_pos_iff.mpr nz
  have hnorm : ‖v‖ = 1 := by
    change ‖‖(u : E)‖⁻¹ • (u : E)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr positive), inv_mul_cancel₀ positive.ne']
  have nv : v ≠ 0 := by intro hz; simp [hz] at hnorm
  have mem : v ∈ L := L.smul_mem _ u.property
  exact ⟨v, hnorm, Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 mem)
    ((finrank_span_singleton nv).trans oneDimensional.symm)⟩

theorem basis_of_spanning_line_cover {S : Set E}
    (spans : Submodule.span ℝ S = ⊤) (covers : CoveredByLines S (finrank ℝ E)) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, (∀ i, ‖b i‖ = 1) ∧
      ∀ x ∈ S, ∃ i, x ∈ ℝ ∙ b i := by
  obtain ⟨L, atMost, lines, cover⟩ := covers
  have generators (i : ↥L) : ∃ v : E, ‖v‖ = 1 ∧ (ℝ ∙ v) = i.val :=
    unit_generator i.val (lines i.val i.property)
  choose v unit line using generators
  have vSpan : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply top_unique
    rw [← spans]
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨L₀, hL, mem⟩ := cover x hx
    let i : ↥L := ⟨L₀,hL⟩
    have element : v i ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.subset_span (Set.mem_range_self i)
    have inc := (Submodule.span_singleton_le_iff_mem (v i) _).2 element
    exact inc ((line i).symm ▸ mem)
  have atLeast := finrank_le_of_span_eq_top vSpan
  have exactCount : Fintype.card ↥L = finrank ℝ E :=
    le_antisymm (by simpa only [Fintype.card_coe] using atMost) atLeast
  have indep : LinearIndependent ℝ v := by
    apply linearIndependent_iff_card_le_finrank_span.mpr
    change Fintype.card ↥L ≤ finrank ℝ (Submodule.span ℝ (Set.range v))
    rw [vSpan, finrank_top, exactCount]
  let b₀ := Basis.mk indep (le_of_eq vSpan.symm)
  let e := Fintype.equivFinOfCardEq exactCount
  let b := b₀.reindex e
  have reads (i : Fin (finrank ℝ E)) : b i = v (e.symm i) := by
    simp only [b, b₀, Basis.reindex_apply, Basis.mk_apply]
  refine ⟨b, fun i => by rw [reads]; exact unit _, ?_⟩
  intro x hx
  obtain ⟨L₀, hL, mem⟩ := cover x hx
  let i : ↥L := ⟨L₀,hL⟩
  refine ⟨e i, ?_⟩
  rw [reads, Equiv.symm_apply_apply, line i]
  exact mem

section Slices

variable {n : ℕ} (b : Basis (Fin n) ℝ E)

omit [FiniteDimensional ℝ E] in
private theorem coord_of_smul (i j : Fin n) (t : ℝ) :
    b.coord i (t • b j) = t * (if j = i then 1 else 0) := by
  rw [map_smul, Basis.coord_apply, Basis.repr_self_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
theorem coord_ne_zero_on_line {i : Fin n} {x : E} (hx : x ≠ 0) (hline : x ∈ ℝ ∙ b i) :
    b.coord i x ≠ 0 := by
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hline
  have tn : t ≠ 0 := fun h => hx (by simp [h])
  simpa only [coord_of_smul, ite_true, mul_one] using tn

omit [FiniteDimensional ℝ E] in
theorem coord_zero_on_other_line {i j : Fin n} (hij : i ≠ j) {x : E}
    (hline : x ∈ ℝ ∙ b j) : b.coord i x = 0 := by
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hline
  rw [coord_of_smul, ite_eq_right hij.symm, mul_zero]

omit [FiniteDimensional ℝ E] in
/-- No line can be redundant in a spanning support carried by
a basis line union: the missing basis coordinate would vanish. -/
theorem meets_every_basis_line {S : Set E} (span : Submodule.span ℝ S = ⊤)
    (covers : ∀ x ∈ S, ∃ j, x ∈ ℝ ∙ b j) (i : Fin n) :
    ∃ x ∈ S, x ∈ ℝ ∙ b i := by
  by_contra no
  have sub : S ⊆ (b.coord i).ker := by
    intro x hx
    obtain ⟨j, hj⟩ := covers x hx
    have hij : i ≠ j := by intro eq; subst j; exact no ⟨x,hx,hj⟩
    exact LinearMap.mem_ker.mpr (coord_zero_on_other_line b hij hj)
  have bound := Submodule.span_le.mpr sub
  have base : b i ∈ Submodule.span ℝ S := by rw [span]; trivial
  have zero : b.coord i (b i) = 0 := LinearMap.mem_ker.mp (bound base)
  simp only [Basis.coord_apply, Basis.repr_self_apply, ite_true, one_ne_zero] at zero

variable {A : Type*} [MeasurableSpace A] [TopologicalSpace A]
  [SecondCountableTopology A] [OpensMeasurableSpace A]

def lineSlice (dir : A → E) (i : Fin n) : Set A := {u | dir u ∈ ℝ ∙ b i}

omit [FiniteDimensional ℝ E] [SecondCountableTopology A] in
theorem lineSlice_measurable {dir : A → E} (dc : Continuous dir) (i : Fin n) :
    MeasurableSet (lineSlice b dir i) :=
  ((Submodule.closed_of_finiteDimensional (ℝ ∙ b i)).preimage dc).measurableSet

omit [OpensMeasurableSpace A] in
/-- Each actual covering line has positive measure. We exhibit
an open nonzero-coordinate neighborhood of a support point
which almost surely stays in that line. -/
theorem positive_line_mass (ν : Measure A) {dir : A → E} (dc : Continuous dir)
    (nonzero : ∀ u, dir u ≠ 0) (span : Submodule.span ℝ (dir '' ν.support) = ⊤)
    (covers : ∀ x ∈ dir '' ν.support, ∃ i, x ∈ ℝ ∙ b i) (i : Fin n) :
    0 < ν (lineSlice b dir i) := by
  obtain ⟨x, ⟨u, hSupport, rfl⟩, onLine⟩ := meets_every_basis_line b span covers i
  let U : Set A := {w | b.coord i (dir w) ≠ 0}
  have openU : IsOpen U := isOpen_ne_fun ((b.coord i).continuous_of_finiteDimensional.comp dc) continuous_const
  have uU : u ∈ U := coord_ne_zero_on_line b (nonzero u) onLine
  have pos : 0 < ν U := (Measure.mem_support_iff_forall u).mp hSupport U (openU.mem_nhds uU)
  have aeSupport : ∀ᵐ u ∂ν, u ∈ ν.support := Measure.support_mem_ae
  refine pos.trans_le (measure_mono_ae (aeSupport.mono (fun w hw hU => ?_)))
  obtain ⟨j, hj⟩ := covers (dir w) ⟨w,hw,rfl⟩
  by_cases same : i = j
  · subst j
    exact hj
  · exact (hU (coord_zero_on_other_line b same hj)).elim

omit [FiniteDimensional ℝ E] in
private theorem abs_inner_eq_of_unit_line {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (line : u ∈ ℝ ∙ v) (x : E) :
    |⟪u,x⟫_ℝ| = |⟪v,x⟫_ℝ| := by
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp line
  have absT : |t| = 1 := by simpa only [norm_smul, Real.norm_eq_abs, hv, mul_one] using hu
  rw [real_inner_smul_left, abs_mul, absT, one_mul]

omit [FiniteDimensional ℝ E] in
/-- The literal integrated norm power is the finite weighted
sum along the spanning lines. Antipodal signs disappear only
because the kernel is the absolute power of the inner product. -/
theorem integral_on_basis_lines (ν : Measure A) [IsFiniteMeasure ν] {dir : A → E}
    (dc : Continuous dir) (unitDir : ∀ u, ‖dir u‖ = 1)
    (unitBasis : ∀ i, ‖b i‖ = 1)
    (covers : ∀ x ∈ dir '' ν.support, ∃ i, x ∈ ℝ ∙ b i) (p : ℝ) (x : E) :
    (∫ u, |⟪dir u, x⟫_ℝ| ^ p ∂ν) =
      ∑ i, ν.real (lineSlice b dir i) * |⟪b i, x⟫_ℝ| ^ p := by
  let h (i : Fin n) := (lineSlice b dir i).indicator (fun _ => |⟪b i, x⟫_ℝ| ^ p)
  have ih (i : Fin n) : Integrable (h i) ν :=
    (integrable_const _).indicator (lineSlice_measurable b dc i)
  calc
    _ = ∫ u, ∑ i, h i u ∂ν := by
      apply integral_congr_ae
      have aeSupport : ∀ᵐ u ∂ν, u ∈ ν.support := Measure.support_mem_ae
      refine aeSupport.mono (fun u hu => ?_)
      obtain ⟨i, hi⟩ := covers (dir u) ⟨u,hu,rfl⟩
      have nz : dir u ≠ 0 := fun e => by simpa [e] using (unitDir u)
      change |⟪dir u,x⟫_ℝ| ^ p = ∑ j, h j u
      rw [Finset.sum_eq_single i]
      · have good : u ∈ lineSlice b dir i := hi
        change |⟪dir u,x⟫_ℝ| ^ p =
          (lineSlice b dir i).indicator (fun _ => |⟪b i,x⟫_ℝ| ^ p) u
        rw [Set.indicator_of_mem good, abs_inner_eq_of_unit_line (unitDir u) (unitBasis i) hi x]
      · intro j _ hj
        have out : dir u ∉ ℝ ∙ b j := fun h => (coord_ne_zero_on_line b nz hi)
          (coord_zero_on_other_line b hj.symm h)
        have outside : u ∉ lineSlice b dir j := out
        exact Set.indicator_of_notMem outside _
      · simp
    _ = ∑ i, ∫ u, h i u ∂ν := integral_finsetSum _ (fun i _ => ih i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show h i = (lineSlice b dir i).indicator (fun _ => |⟪b i, x⟫_ℝ| ^ p) from rfl,
        integral_indicator (lineSlice_measurable b dc i), setIntegral_const, smul_eq_mul]

end Slices
end
end KiwiLean.R192.LineSupportBasis
