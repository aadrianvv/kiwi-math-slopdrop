import KiwiLean.R404.MomentBudget

/-! # A four-arm bound for every finite family of sites

The sites may be arbitrarily close. For a chosen ordering, each
site contributes either the radius cost or a sum of inverse
powers of distances to preceding sites. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal
open scoped ENNReal NNReal Topology Classical

theorem conditional_bound {K : ℝ} (k1 : 1 ≤ K) (fr : FrozenOrder K)
    {t : ℕ} (tp : 1 ≤ t) (rank : Site → ℕ)
    (d : ℕ) (dp : 1 ≤ d) (dt : d < 2*t)
    (A : Finset Site) (sp : Spaced A d) (inj : InjOn rank A)
    {U : Set Site} (fin : U.Finite) {h : Site → ℕ} (cov : Covered A d h U)
    {E : Set Config} (read : Pivotal.ReadsSites U E) :
    (siteLaw half).real (E ∩ hit A t) ≤ (siteLaw half).real E * total K t rank A h := by
  induction d using (measure (fun k : ℕ => t-k)).wf.induction generalizing A U h E with
  | h d ih =>
    have outer : d/4 ≤ t := by omega
    by_cases endCase : t ≤ d
    · have sub : E ∩ hit A t ⊆ E ∩ checks A d h := fun _ h' =>
        ⟨h'.1,(hit_check Finset.Subset.rfl Finset.Subset.rfl outer h h'.2).1⟩
      exact (measureReal_mono sub).trans
        ((intersection_price k1 fr dp sp Finset.Subset.rfl fin cov read).trans
          (mul_le_mul_of_nonneg_left (charge_finish k1 tp endCase rank A h) measureReal_nonneg))
    obtain ⟨B,sub,sep,close⟩ := choose_net rank d dp A inj
    let X := Near A B d
    have xa : X ⊆ A := Finset.filter_subset _ _
    have cont : ∀ i ∈ A \ B, ∃ j ∈ B, latticeDist i j ≤ 2*d := by
      intro i hi
      obtain ⟨j,hj,_,le⟩ := close i hi
      exact ⟨j,hj,le⟩
    have rest := update_covered dp sp cov sub cont
    have next := ih (2*d) (by change t-2*d < t-d;omega) (by omega) (by omega) B sep
      (inj.mono sub) (fin.union (rings_finite X d h)) rest (read.inter (reads_checks X d h))
    have incl : E ∩ hit A t ⊆ E ∩ checks X d h ∩ hit B t := by
      intro w hw
      obtain ⟨a,b⟩ := hit_check xa sub outer h hw.2
      exact ⟨⟨hw.1,a⟩,b⟩
    apply (measureReal_mono incl).trans (next.trans _)
    have price := intersection_price k1 fr dp sp xa fin cov read
    apply (mul_le_mul_of_nonneg_right price (total_nn k1 ..)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (charge_step k1 dp t rank sp sub close h) measureReal_nonneg

theorem finite_bound {K : ℝ} (k1 : 1 ≤ K) (fr : FrozenOrder K)
    {t : ℕ} (tp : 1 ≤ t) (rank : Site → ℕ) (A : Finset Site) (inj : InjOn rank A) :
    (siteLaw half).real (hit A t) ≤ budget K ^ A.card * ∏ i ∈ A, cost t rank A i := by
  have sp : Spaced A 1 := fun _ _ _ _ ne => latticeDist_pos_of_ne ne
  have cov : Covered A 1 (fun _ => 0) ∅ := by intro p hp;exact (notMem_empty p hp).elim
  have rd : Pivotal.ReadsSites ∅ univ := fun _ _ _ => Iff.rfl
  simpa [total,allowance] using
    conditional_bound k1 fr tp rank 1 le_rfl (by omega) A sp inj finite_empty cov rd

#print axioms finite_bound
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
