import KiwiLean.R404.SnapshotJumps

/-! # Dense families of nested quad tests

Use the same padding parameter for all tests. The index includes
an arbitrary refinement, preserving density at every padding. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Snapshot
open Set Filter MeasureTheory GPSQuad
open scoped ENNReal Topology

abbrev Index := (↥testFamily) × ℕ
def pad (t : ℝ) (i : Index) : Quad Plane := padded i.1.val (t / ((i.2:ℝ)+1))

theorem dense_pad (t : ℝ) : Dense (range (pad t)) := by
  have sub : testFamily ⊆ closure (range (pad t)) := by
    intro q hq
    have tend : Tendsto (fun n : ℕ => t / ((n:ℝ)+1)) atTop (𝓝 0) := by
      simpa only [← mul_div_assoc,mul_one,mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
    have lim := ((continuous_padded q).tendsto 0).comp tend
    rw [padded_zero] at lim
    exact mem_closure_of_tendsto lim (Eventually.of_forall fun n => ⟨(⟨q,hq⟩,n),rfl⟩)
  exact fun q => (closure_minimal sub isClosed_closure) (testFamily_dense q)

theorem easier (i : Index) {t u : ℝ} (tp : 0 < t) (tu : t < u) (u1 : u < 1) :
    Robust (pad u i) (pad t i) := by
  let k := (i.2:ℝ)+1
  let q := i.1.val
  have k1 : 1 ≤ k := by unfold k;linarith [Nat.cast_nonneg (α:=ℝ) i.2]
  have kp := zero_lt_one.trans_le k1
  have a : 0 < t/k := by positivity
  have b : t/k < u/k := (div_lt_div_iff_of_pos_right kp).mpr tu
  have c : u/k < 1 := (div_lt_one kp).mpr (u1.trans_le k1)
  have gap : margin q (t/k) < margin q (u/k) := by
    rw [margin,margin,max_eq_right a.le,max_eq_right (a.trans b).le,
      min_eq_right (b.trans c).le,min_eq_right c.le]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right b (sub_pos.mpr q.left_lt_right))
      (by norm_num)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have e : (q.chart x).1 = q.left+margin q (t/k) := hx.1
    change (q.chart x).1 < q.left+margin q (u/k)
    exact e.trans_lt (by gcongr)
  · intro x hx
    have e : (q.chart x).1 = q.right-margin q (t/k) := hx.1
    change q.right-margin q (u/k) < (q.chart x).1
    exact (sub_lt_sub_left gap _).trans_eq e.symm
  · intro x hx
    exact hx.2.2.trans_lt (add_lt_add_right gap _)

def allTests (S : Finset Index) (t : ℝ) : Set State := {x | ∀ i ∈ S, pad t i ∈ x.crossed}

theorem closed (S : Finset Index) (t : ℝ) : IsClosed (allTests S t) := by
  have eq : allTests S t = ⋂ i ∈ S, {x : State | pad t i ∈ x.crossed} := by
    ext; simp [allTests]
  rw [eq]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => fixed_crossing_closed _

theorem interior_tests (S : Finset Index) {t u : ℝ} (tp : 0 < t) (tu : t < u) (u1 : u < 1) :
    allTests S t ⊆ interior (allTests S u) := by
  let U := fun i => GPSHereditary.hit (r := @Robust Plane _) {Q | Robust (pad u i) Q}
  have op : IsOpen (⋂ i ∈ S, U i) :=
    isOpen_biInter_finset fun i _ =>
      GPSHereditary.isOpen_hit (GPSHereditary.OpenUpper.above_open _)
  have sub : (⋂ i ∈ S, U i) ⊆ allTests S u := by
    intro x h i hi
    obtain ⟨Q,eq,m⟩ := mem_iInter₂.mp h i hi
    exact x.lower eq m
  exact fun _ h => interior_maximal sub op (mem_iInter₂.mpr fun i hi =>
    ⟨_,easier i tp tu u1,h i hi⟩)

theorem monotone_tests (S : Finset Index) : MonotoneOn (allTests S) (Ioo 0 1) := by
  intro t ht u hu tu
  rcases tu.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (interior_tests S ht.1 lt hu.2).trans interior_subset

#print axioms dense_pad
#print axioms interior_tests
end KiwiLean.R404.Triangular.GPSPlane.Snapshot
