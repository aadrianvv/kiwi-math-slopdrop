import KiwiLean.R404.Dec23GPSClusterWireScore
import KiwiLean.R404.Dec23GPSGateScores
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Any number of terminals on ONE macroscopic cluster, not a collection of
pairwise hits. Works directly on the Hausdorff bag of supports (possibly
empty) appearing in the finite-box CCK/Yao statements. No nearcritical
area, marked convergence, labelling, ordering or cutoff density is needed.
A continuous common slack displaces arbitrary distinct aperture levels. -/
noncomputable section
open Real Set Filter Metric MeasureTheory TopologicalSpace
open scoped ENNReal Topology Classical
namespace KiwiLean.R404.GPSGate
open GPSWire
variable {X I:Type*} [MetricSpace X] [Fintype I] [Nonempty I]
def worst (f:I→X→ℝ) (cf:∀i,Continuous (f i)) (t:I→ℝ) (C:Piece X):ℝ:=
  Finset.univ.sup' Finset.univ_nonempty (fun i=>score (f i) (cf i) C-t i)
theorem continuous_worst (f:I→X→ℝ) (cf:∀i,Continuous (f i)) (t:I→ℝ):Continuous (worst f cf t):=
  Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _=>(continuous_score (f i) (cf i)).sub continuous_const)

def clipped (f:I→X→ℝ) (cf:∀i,Continuous (f i)) (t:I→ℝ) (a:ℝ) (K:Ensemble X):NonemptyCompacts ℝ:=
  ⟨K.map (worst f cf t) (continuous_worst f cf t) ⊔ {a},⟨a,Or.inr (mem_singleton a)⟩⟩
theorem continuous_clipped (f:I→X→ℝ) (cf:∀i,Continuous (f i)) (t:I→ℝ) (a:ℝ):Continuous (clipped f cf t a):=by
  apply NonemptyCompacts.isEmbedding_toCompacts.continuous_iff.mpr
  exact (continuous_worst f cf t).compacts_map.sup continuous_const

/-- This min works for negative as well as positive slack; using distance
to zero would not distinguish strictly interior configurations. -/
def manyScore (f:I→X→ℝ) (cf:∀i,Continuous (f i)) (t:I→ℝ) (a:ℝ) (K:Ensemble X):ℝ:=
  sInf (clipped f cf t a K:Set ℝ)
theorem continuous_manyScore (f:I→X→ℝ) (cf:∀i,Continuous (f i)) (t:I→ℝ) (a:ℝ):Continuous (manyScore f cf t a):=by
  let infimum:NonemptyCompacts ℝ→ℝ:=fun V=>sInf (V:Set ℝ)
  have side (V W:NonemptyCompacts ℝ):infimum V-infimum W≤dist V W:=by
    by_contra! h
    have d:dist W V< infimum V-infimum W:=by rwa [dist_comm]
    have low:infimum W∈W:=W.isCompact.sInf_mem W.nonempty
    obtain ⟨z,hz,near⟩:=exists_dist_lt_of_hausdorffDist_lt low d (hausdorffEDist_ne_top_of_nonempty_of_bounded
      W.nonempty V.nonempty W.isCompact.isBounded V.isCompact.isBounded)
    rw [Real.dist_eq,abs_lt] at near
    have minv:infimum V≤z:=csInf_le V.isCompact.bddBelow hz
    linarith only [near.1,minv]
  have cont:Continuous infimum:=by
    apply (LipschitzWith.of_dist_le' (K:=(1:ℝ)) _).continuous
    intro V W;rw [one_mul,Real.dist_eq,abs_le]
    have l:=side W V;rw [dist_comm] at l
    exact ⟨by linarith only [l],side V W⟩
  exact cont.comp (continuous_clipped f cf t a)

theorem one_cluster_all (f:I→X→ℝ) (cf:∀i,Continuous (f i)) (nn:∀i x,0≤f i x) (t:I→ℝ)
    (a r:ℝ) (guard:r≤a) (K:Ensemble X):
    manyScore f cf t a K<r ↔ ∃C∈K,∀i,∃x∈(C:Set X),f i x<t i+r:=by
  let V:=clipped f cf t a K
  have H:sInf (V:Set ℝ)∈V:=V.isCompact.sInf_mem V.nonempty
  have each (C:Piece X):worst f cf t C<r↔∀i,∃x∈(C:Set X),f i x<t i+r:=by
    simp only [worst,Finset.sup'_lt_iff,Finset.mem_univ,true_implies]
    exact forall_congr' (fun i=>((show score (f i) (cf i) C-t i<r ↔ score (f i) (cf i) C<t i+r by constructor <;> intro H <;> linarith only [H]).trans (fired (f i) (cf i) (nn i) _ C)))
  constructor
  · intro yes
    rcases (show sInf (V:Set ℝ)∈K.map (worst f cf t) (continuous_worst f cf t) ∨ sInf (V:Set ℝ)∈({a}:Set ℝ) from H) with ⟨C,hC,eq⟩|top
    · exact ⟨C,hC,(each C).mp (eq.trans_lt yes)⟩
    · exact (guard.not_gt ((mem_singleton_iff.mp top) ▸ yes)).elim
  · rintro ⟨C,hC,no⟩
    have mem:worst f cf t C∈V:=Or.inl ⟨C,hC,rfl⟩
    exact (csInf_le V.isCompact.bddBelow mem).trans_lt ((each C).mpr no)

#print axioms one_cluster_all
#print axioms continuous_manyScore
end KiwiLean.R404.GPSGate
