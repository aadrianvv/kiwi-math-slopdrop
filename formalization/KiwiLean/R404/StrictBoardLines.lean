import KiwiLean.R404.RSWIncrement
import KiwiLean.R404.TriangularModel

/-! Exact line probabilities on the Bernoulli triangular lattice. The first inner
row forces a crossing and the first closed inner column excludes every crossing.
There are n−1 colored sites on either line, including for the smallest board. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Aspect
open Set ProbabilityTheory MeasureTheory
open scoped ENNReal

private def segment (e : ℤ → Site) (n : ℕ) (b : Bool) : Set Config :=
  {ω | ∀ i : ℤ, 0 < i → i < (n : ℤ) → ω (e i) = b}

private theorem segment_eq (e : ℤ → Site) (n : ℕ) (b : Bool) :
    segment e n b = (↑((Finset.Ioo 0 (n : ℤ)).image e) : Set Site).pi
      (fun _ => ({b} : Set Bool)) := by
  ext ω
  constructor
  · intro h z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact h i (Finset.mem_Ioo.mp hi).1 (Finset.mem_Ioo.mp hi).2
  · intro h i lo hi
    exact h (e i) (Finset.mem_image.mpr ⟨i,Finset.mem_Ioo.mpr ⟨lo,hi⟩,rfl⟩)

theorem segment_mass (p : Set.Icc (0:ℝ) 1) (e : ℤ → Site) (he : Function.Injective e)
    (n : ℕ) (b : Bool) :
    (siteLaw p).real {ω | ∀ i : ℤ, 0 < i → i < (n : ℤ) → ω (e i) = b} =
      (bernoulliMeasure true false p).real {b} ^ (n-1) := by
  change (siteLaw p).real (segment e n b) = _
  rw [segment_eq, measureReal_def, siteLaw,
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _), ENNReal.toReal_prod,
    Finset.prod_const, Finset.card_image_of_injective _ he, Int.card_Ioo,
    show ((n : ℤ) - 0 - 1).toNat = n-1 by omega]
  rfl

theorem row_mass (p : Set.Icc (0:ℝ) 1) (n : ℕ) :
    (siteLaw p).real (row n) = (p : ℝ) ^ (n-1) := by
  unfold row
  rw [segment_mass p (fun i => (i,1)) (fun _ _ h => congrArg Prod.fst h) n true,
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
      (by simp) (by simp)]

theorem column_mass (p : Set.Icc (0:ℝ) 1) (n : ℕ) :
    (siteLaw p).real (column n) = (1 - (p : ℝ)) ^ (n-1) := by
  unfold column
  rw [segment_mass p (fun i => (1,i)) (fun _ _ h => congrArg Prod.snd h) n false,
    bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by simp) (by simp)]

theorem column_measurable (n : ℕ) : MeasurableSet (column n) := by
  change MeasurableSet (segment (fun i => (1,i)) n false)
  rw [segment_eq]
  exact (measurableSet_pi (Finset.finite_toSet _).countable).mpr
    (Or.inl fun _ _ => measurableSet_singleton _)

theorem siteLaw_lines :
    Lines (fun (p : Set.Icc (0:ℝ) 1) w h => (siteLaw p).real (board adjacent w h))
      (fun p => (p : ℝ)) := by
  apply lines_of_product (P := fun p => (siteLaw p).real) (adj := adjacent)
  · intro i
    exact Or.inl ⟨by simp, rfl⟩
  · exact fun p => p.property
  · exact fun _ _ _ h => measureReal_mono h
  · intro p n hd
    rw [← measureReal_union hd (column_measurable n)]
    exact measureReal_le_one
  · exact fun p n _ => row_mass p n
  · exact fun p n _ => column_mass p n

#print axioms siteLaw_lines
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Aspect
