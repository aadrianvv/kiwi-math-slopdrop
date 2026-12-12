module

public import KiwiLean.P1aSupport.P1aLimitMass
public import Mathlib.Analysis.InnerProductSpace.Continuous

@[expose] public section

namespace KiwiLean.P1a
open Filter Set
open scoped BigOperators Topology RealInnerProductSpace

/-- A common power diagram strictly realizing a labeled point list,
in its equivalent affine-score formulation. -/
def StrictlyRealized {V P X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (pos : X→V) (label : X→P) : Prop :=
  ∃ (v : P→V) (a : P→ℝ), ∀ x j, j≠label x →
    ⟪v j,pos x⟫+a j < ⟪v (label x),pos x⟫+a (label x)

/-- A single integral labeling works at arbitrarily close point lists,
provided supported positions have representatives strictly inside the
corresponding smoothed affine cells. -/
theorem nearby_regular_of_approximate_proportions
    {V P C : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype C] [DecidableEq C]
    (X : Finset V) (col : V→C)
    (d k : ℕ) (hd : 0<d) (hdk : d≤k)
    (mass : ℕ → P → Point X → ℝ) (err ε : ℕ→ℝ)
    (hm : ∀ n l x,0≤mass n l x ∧ mass n l x≤1)
    (hpoint : ∀ n x,∑ l,mass n l x=1)
    (hcell : ∀ l,Tendsto (fun n => ∑ x,mass n l x) atTop (𝓝 (k:ℝ)))
    (herr : Tendsto err atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hcap : ∀ n l,(d:ℝ)≤cappedMass (colorMass (fun x : Point X => col x.val) (mass n l))+err n)
    (v : ℕ→P→V) (a : ℕ→P→ℝ)
    (hrep : ∀ n l x,0<mass n l x → ∃ y : V, ‖y-x.val‖≤ε n ∧
      ∀ m, m≠l → ⟪v n m,y⟫+a n m < ⟪v n l,y⟫+a n l) :
    ∃ assign : Point X → P,
      (∀ l,(assignedCell assign l).card=k ∧ d≤((assignedCell assign l).image col).card) ∧
      ∀ r>0, ∃ pos : Point X→V, (∀ x,‖pos x-x.val‖<r) ∧ StrictlyRealized pos assign := by
  classical
  obtain ⟨M,s,hs,hlim,hM,hPt,hCe,hCa⟩ :=
    limit_point_proportions (fun x : Point X => col x.val) d k mass err hm hpoint hcell herr hcap
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  obtain ⟨w,g,hSplit,hPoints,hColors,hCells⟩ :=
    fractional_witness_filler (fun x : Point X => col x.val) M d k hdR hM hPt hCe hCa
  obtain ⟨assign,hPos,hCounts⟩ := round_support_allocation col d k hd hdk M w g hSplit hPoints hColors hCells
  refine ⟨assign,hCounts,?_⟩
  intro r hr
  have he : ∀ᶠ n in atTop, ε (s n)<r :=
    (hε.comp hs.tendsto_atTop).eventually_lt_const hr
  have hp (x : Point X) : ∀ᶠ n in atTop,0<mass (s n) (assign x) x :=
    (hlim (assign x) x).eventually_const_lt (hPos x)
  have hAll : ∀ᶠ n in atTop, ∀ x,0<mass (s n) (assign x) x :=
    Filter.eventually_all.mpr hp
  obtain ⟨n,hεn,hn⟩ := (he.and hAll).exists
  choose pos hdist hcs using fun x => hrep (s n) (assign x) x (hn x)
  exact ⟨pos,fun x => (hdist x).trans_lt hεn, v (s n), a (s n),hcs⟩

#print axioms nearby_regular_of_approximate_proportions
end KiwiLean.P1a
