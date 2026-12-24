import KiwiLean.R404.ExteriorPatch

/-! A choice of landing patches retaining a fixed fraction of the
exterior probability. The four long central gates are independent
of these truncated walks, including the colours at first contact. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped Classical

theorem exterior_selection (p : Icc (0:ℝ) 1) {n R m h D : ℕ} {z : Site} (dp : 1 ≤ D)
    (hp : 0 < h) (small : 69*h < R) (size : 2*R ≤ 160*D*h) :
    ∃ u : Bool → Bool → Site, (siteLaw p).real (exterior n z R m) *
      (siteLaw p).real (cross h (34*h) (34*h)) ≤
      ((644*D:ℕ):ℝ)^4 * (siteLaw p).real (anchored n z R m h u ∩ centre z h) := by
  let I := Bool → Bool → ↥(cutGrid R h D)
  let point := fun (j : I) (s t : Bool) => z + (j s t).val
  let E := fun j : I => anchored n z R m h (point j)
  have cover : exterior n z R m ⊆ ⋃ j : I, E j := by
    rintro ω ⟨A⟩
    have land (s t : Bool) : ∃ q ∈ cutGrid R h D, A.hit s t ∈ boxAround (z+q) h := by
      let x := A.hit s t - z
      have ex : z+x = A.hit s t := by unfold x; abel
      have edge := latticeDist_add_left z 0 x
      rw [add_zero,ex,A.edge] at edge
      obtain ⟨q,hq,le⟩ := cutGrid_cover size hp dp (x:=x) (by omega) (by omega)
      have bound := (latticeDist_add_left z q x).trans_le le
      rw [ex] at bound
      exact ⟨q,hq,bound⟩
    choose q inGrid near using land
    exact mem_iUnion.mpr ⟨fun s t => ⟨q s t,inGrid s t⟩,A,near⟩
  have card : Fintype.card I ≤ (644*D)^4 := by
    simp only [I,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,← pow_mul]
    exact Nat.pow_le_pow_left (cutGrid_card ..) _
  have grid : (cutGrid R h D).Nonempty := by
    refine ⟨((R:ℤ),-(R:ℤ)),?_⟩
    have line : -(R:ℤ) ∈ lines R h D := Finset.mem_image.mpr
      ⟨0,Finset.mem_range.mpr (by omega),by simp⟩
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
      (Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ line))))))
  obtain ⟨q,hq⟩ := grid
  have ne : (Finset.univ : Finset I).Nonempty := ⟨fun _ _ => ⟨q,hq⟩,Finset.mem_univ _⟩
  obtain ⟨j,_,best⟩ := Finset.exists_max_image (Finset.univ : Finset I)
    (fun i => (siteLaw p).real (E i)) ne
  refine ⟨point j,?_⟩
  have price : (siteLaw p).real (exterior n z R m) ≤ ((644*D:ℕ):ℝ)^4 * (siteLaw p).real (E j) := by
    apply ((measureReal_mono cover).trans (measureReal_iUnion_fintype_le E)).trans
    apply (Finset.sum_le_sum best).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) measureReal_nonneg
  have same : (siteLaw p).real (centre z h) = (siteLaw p).real (cross h (34*h) (34*h)) :=
    (measurePreserving_shiftConfig p z).measureReal_preimage
      ((cross_reads ..).measurableSet (finite_boxAround 0 _)).nullMeasurableSet
  have off : Disjoint (axisRectangle 0 0 n n ∩ {x | R ≤ latticeDist z x}) (boxAround z (69*h)) :=
    Set.disjoint_left.mpr fun _ a b => small.not_ge (le_trans a.2 b)
  have prod : (siteLaw p).real (E j ∩ centre z h) =
      (siteLaw p).real (E j) * (siteLaw p).real (centre z h) :=
    measureReal_inter_of_reads p ((axisRectangle_finite ..).subset inter_subset_left)
      (finite_boxAround ..) off (fun _ _ f => anchored_reads _ _ _ _ _ _ (fun {_} hz => f _ hz))
      (fun _ _ f => centre_reads _ _ (fun {_} hz => f _ hz))
  rw [prod,same,← mul_assoc]
  exact mul_le_mul_of_nonneg_right price measureReal_nonneg

#print axioms exterior_selection
end KiwiLean.R404.Triangular.Nolin.Gates
