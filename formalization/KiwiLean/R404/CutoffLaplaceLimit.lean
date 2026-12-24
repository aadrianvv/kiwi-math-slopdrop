import KiwiLean.R404.CutoffLaplaceTests

/-! # A single scalar critical Laplace test for one negative snapshot

Each observable counts initially important sites in an arbitrary
fixed union of cells. The mask and count support are deterministic.
No mesh-dependent family of marked sites occurs in the criterion. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal ArmMenger GPSQuad Metric Snapshot
open scoped ENNReal NNReal Topology Classical

theorem quadrature_mono (M : ℕ) (e γ : ℝ) (S : Finset Index) :
    MonotoneOn (quadrature M e γ S) (Ioo 0 1) := by
  intro t ht u hu le i
  have sub : simultaneous S t i ⊆ simultaneous S u i := by
    rw [test_preimage,test_preimage]
    exact preimage_mono (monotone_tests S ht hu le)
  simp only [quadrature,integral_eq _ _ _ (measurable_simultaneous S _ i)]
  exact ENNReal.ofReal_le_ofReal (measureReal_mono (preimage_mono sub))

theorem quadrature_compared (M : ℕ) (e γ : ℝ) (S : Finset Index)
    (test : ∀ B D : Finset Site, compared (laplace e γ S B D)) :
    compared (quadrature M e γ S) := by
  intro t u tp tu u1
  have tp' : (0:ℝ) < t := by exact_mod_cast tp
  have tu' : (t:ℝ) < u := by exact_mod_cast tu
  have u1' : (u:ℝ) < 1 := by exact_mod_cast u1
  have count : (⋃ B : Finset Site, ⋃ D : Finset Site, jumps (laplace e γ S B D)).Countable :=
    countable_iUnion fun B => countable_iUnion fun D =>
      countable_jumps (test B D) (laplace_mono ..)
  have miss : ¬ Ioo (t:ℝ) u ⊆ ⋃ B : Finset Site, ⋃ D : Finset Site, jumps (laplace e γ S B D) :=
    fun h => not_le.mpr tu' (Cardinal.Real.Ioo_countable_iff.mp (count.mono h))
  obtain ⟨v,⟨tv,vu⟩,out⟩ := Set.not_subset.mp miss
  have hv : v ∈ Ioo (0:ℝ) 1 := ⟨tp'.trans tv,vu.trans u1'⟩
  have conv (B D : Finset Site) : ∃ p, Tendsto (laplace e γ S B D v) atTop (𝓝 p) := by
    refine ⟨_,tendsto_of_liminf_eq_limsup rfl (le_antisymm ?_ (liminf_le_limsup ..))⟩
    exact not_lt.mp fun lt => out (mem_iUnion.mpr ⟨B,mem_iUnion.mpr ⟨D,hv,lt⟩⟩)
  obtain ⟨p,hp⟩ := quadrature_limits M e γ S v fun B _ D hD =>
    laplace_converges hD (conv B D).choose_spec
  have lo := quadrature_mono M e γ S ⟨tp',tu'.trans u1'⟩ hv tv.le
  have hi := quadrature_mono M e γ S hv ⟨tp'.trans tu',u1'⟩ vu.le
  exact (limsup_le_limsup (Eventually.of_forall lo)).trans ((hp.limsup_eq.trans_le hp.liminf_eq.symm.le).trans
    (liminf_le_liminf (Eventually.of_forall hi)))

def LaplaceTests (e : ℝ) : Prop :=
  ∀ S : Finset Index, ∃ᶠ γ in 𝓝[>] (0:ℝ), ∀ B D : Finset Site, compared (laplace e γ S B D)

theorem cells_of_laplace {e : ℝ} (input : LaplaceTests e) : CellTests e := by
  intro S t u tp tu u1
  exact Eventually.of_forall fun L => (input S).mono fun γ test =>
    quadrature_compared ⌈L/γ⌉₊ e γ S test t u tp tu u1

theorem snapshot_of_laplace {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), LaplaceTests e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) :=
  snapshot_of_cells dp order (input.mono fun _ h => cells_of_laplace h)

#print axioms snapshot_of_laplace
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
