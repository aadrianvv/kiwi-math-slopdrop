import KiwiLean.R404.TriangularModel
import KiwiLean.R404.ReservoirInfiniteProduct
import Mathlib.Probability.Independence.InfinitePi

/-! R404: regroup the actual triangular Bernoulli site law by pairwise
disjoint hidden regions and their exterior. A measurable event entirely
in that exterior leaves the hidden counts independent. The unproved
geometric step is to show that outermost-circuit records satisfy this
hypothesis and give the required count and mass estimates. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Real ProbabilityTheory Classical

namespace KiwiLean.R404.Triangular

theorem independent_site_bits (p : Set.Icc (0 : ℝ) 1) :
    iIndepFun (fun (x : Site) (ω : Config) => ω x) (siteLaw p) :=
  iIndepFun_infinitePi (P := fun _ : Site => bernoulliMeasure true false p)
    (X := fun _ => id) (fun _ => measurable_id)

theorem open_site_mass (p : Set.Icc (0 : ℝ) 1) (x : Site) :
    (siteLaw p).real {ω | ω x = true} = (p : ℝ) := by
  change (siteLaw p).real ((fun ω : Config => ω x) ⁻¹' {true}) = (p : ℝ)
  rw [← map_measureReal_apply (measurable_pi_apply x) (measurableSet_singleton true),
    siteLaw, Measure.infinitePi_map_eval, bernoulliMeasure_real_apply p (measurableSet_singleton true)]
  simp

/-- Block 'none' is the exact complement of all withheld site sets. -/
def maskBlock {ι : Type*} (D : ι → Set Site) : Option ι → Set Site
  | none => {x | ∀ i, x ∉ D i}
  | some i => D i

/-- The mask permutation exists for any pairwise disjoint interiors.
Neither disjointness nor exterior membership depends on a hidden count. -/
def maskEquiv {ι : Type*} (D : ι → Set Site) (hd : Pairwise (Disjoint on D)) :
    (Σ i : Option ι, maskBlock D i) ≃ Site := by
  refine Equiv.ofBijective (fun w => w.2.val) ⟨?_, ?_⟩
  · intro u v huv
    obtain ⟨i, x, hx⟩ := u
    obtain ⟨j, y, hy⟩ := v
    change x = y at huv
    subst y
    have hij : i = j := by
      cases i with
      | none =>
        cases j with
        | none => rfl
        | some j => exact (hx j hy).elim
      | some i =>
        cases j with
        | none => exact (hy i hx).elim
        | some j =>
          by_cases h : i = j
          · simp [h]
          · exact ((Set.disjoint_left.mp (hd h) hx) hy).elim
    subst j
    rfl
  · intro x
    by_cases h : ∃ i, x ∈ D i
    · obtain ⟨i, hi⟩ := h
      exact ⟨⟨some i, ⟨x,hi⟩⟩, rfl⟩
    · exact ⟨⟨none, ⟨x, fun i hi => h ⟨i,hi⟩⟩⟩, rfl⟩

/-- A direct site-law independence statement for a count statistic of
each fixed hidden region, under any positive-mass exterior-only record.
This applies to the full infinite exterior. -/
theorem hidden_counts_independent {ι : Type*} [Fintype ι] (p : Set.Icc (0 : ℝ) 1)
    (D : ι → Set Site) (hd : Pairwise (Disjoint on D))
    {T : Set (maskBlock D (none : Option ι) → Bool)} (hT : MeasurableSet T)
    (hpos : (Measure.infinitePi fun _ : maskBlock D (none : Option ι) => bernoulliMeasure true false p) T ≠ 0)
    {X : (i : ι) → (maskBlock D (some i) → Bool) → ℕ} (hX : ∀ i, Measurable (X i)) :
    iIndepFun (fun i (ω : Config) => X i (fun x => ω x.val))
      (siteLaw p)[|(infiniteSiteDissection (maskEquiv D hd)) ⁻¹' (T ×ˢ univ)] := by
  exact infiniteSite_hidden_independent (fun _ : Site => bernoulliMeasure true false p)
    (maskEquiv D hd) hT hpos hX

#print axioms independent_site_bits
#print axioms open_site_mass
#print axioms hidden_counts_independent

end KiwiLean.R404.Triangular
