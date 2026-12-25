import KiwiLean.R404.RingRoughSnapshot
import KiwiLean.R404.Dec25CorridorRankedFromFaces

/-! A common sequence of meshes for the stochastic realization is
unnecessary. Real mesh limits follow even if the coupling changes with
the diverging sequence. -/

noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter MeasureTheory Rim Clock
open KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm (critical)
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

theorem all_large_limits (f : ℝ → ℝ)
    (test : ∀ R : ℕ → ℝ, (∀ n, 0 < R n) → Tendsto R atTop atTop →
      ∃ l : ℝ, Tendsto (fun n => f (R n)) atTop (𝓝 l)) :
    ∃ l : ℝ, Tendsto f atTop (𝓝 l) := by
  let A := fun n : ℕ => (n:ℝ)+1
  have large : Tendsto A atTop atTop :=
    tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop
  have pos (n : ℕ) : 0 < A n := by unfold A; positivity
  obtain ⟨l,base⟩ := test A pos large
  refine ⟨l,Metric.tendsto_nhds.mpr ?_⟩
  intro ε ep
  by_contra fail
  have bad (n : ℕ) : ∃ r : ℝ, A n ≤ r ∧ ε ≤ dist (f r) l := by
    by_contra! h
    exact fail (eventually_atTop.mpr ⟨A n,h⟩)
  choose B low high using bad
  let R := fun n : ℕ => if n%2 = 0 then A n else B n
  have bound (n) : A n ≤ R n := by unfold R; split <;> first | exact le_rfl | exact low n
  obtain ⟨v,lim⟩ := test R (fun n => (pos n).trans_le (bound n))
    (tendsto_atTop_mono bound large)
  have even : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    apply tendsto_atTop_mono (f:=id) _ tendsto_id
    intro n; change n ≤ 2*n; omega
  have eq : v = l := by
    have same : Tendsto (fun n : ℕ => f (R (2*n))) atTop (𝓝 l) := by
      simpa only [Function.comp_def,R,Nat.mul_mod_right,ite_true] using base.comp even
    exact tendsto_nhds_unique (lim.comp even) same
  subst v
  obtain ⟨N,ok⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp lim ε ep)
  have contradiction := ok (2*N+1) (by omega)
  rw [show R (2*N+1) = B (2*N+1) by unfold R; rw [ite_eq_right (by omega)]] at contradiction
  exact (high _).not_gt contradiction

theorem cauchy_inter {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {A B : ℕ → Set Ω} (a : eventCauchy μ A) (b : eventCauchy μ B) :
    eventCauchy μ (fun n => A n ∩ B n) := by
  intro ε ep
  filter_upwards [a _ (half_pos ep),b _ (half_pos ep)] with p l r
  have sub : errors (A p.1 ∩ B p.1) (A p.2 ∩ B p.2) ⊆
      errors (A p.1) (A p.2) ∪ errors (B p.1) (B p.2) := by
    intro x h
    simp only [errors,Set.mem_union,Set.mem_sdiff,mem_inter_iff] at h ⊢
    tauto
  exact (measureReal_mono sub).trans
    ((measureReal_union_le ..).trans ((add_le_add l r).trans_eq (add_halves ε)))

#print axioms all_large_limits
#print axioms cauchy_inter
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
