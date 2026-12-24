module

public import KiwiLean.P1aSupport.P1aNormalizedSites
public import KiwiLean.P1aSupport.P1aContinuousAllocation

@[expose] public section

namespace KiwiLean.P1a
open Set Filter
open scoped BigOperators Topology RealInnerProductSpace

/-- Site scores are defined after continuous normalization of the pairwise
site gaps. No two normalized sites approach one another. -/
noncomputable def siteScore {P V X : Type*} [Fintype P] [DecidableEq P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (pos : X→V) (v : SiteConfiguration P V) (l : P) (x : X) : ℝ :=
  ⟪normalizedSite v l,pos x⟫

theorem siteScore_continuous {P V X : Type*} [Fintype P] [DecidableEq P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (pos : X→V) :
    Continuous (siteScore (P := P) pos) := by
  apply continuous_pi
  intro l
  apply continuous_pi
  intro x
  exact (normalizedSite_continuous l).inner continuous_const

theorem siteScore_relabel {P V X : Type*} [Fintype P] [DecidableEq P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (pos : X→V)
    (e : P≃P) (v : SiteConfiguration P V) :
    siteScore pos (relabelSite e v) = siteScore pos v ∘ e := by
  funext l x
  simp [siteScore,normalizedSite_relabel]

noncomputable def siteAllocation {P V X : Type*} [Fintype P] [DecidableEq P] [Fintype X] [Nonempty P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (pos : X→V) (k : ℕ) (hcard : Fintype.card X=Fintype.card P*k) (τ : ℝ) (hτ : 0<τ)
    (v : SiteConfiguration P V) : ↥(BalancedAlloc (P := P) (X := X) k) :=
  balancedOptimizer k hcard τ hτ (siteScore pos v)

theorem siteAllocation_continuous {P V X : Type*} [Fintype P] [DecidableEq P] [Fintype X] [Nonempty P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (pos : X→V) (k : ℕ) (hcard : Fintype.card X=Fintype.card P*k) (τ : ℝ) (hτ : 0<τ) :
    Continuous (siteAllocation (P := P) pos k hcard τ hτ) :=
  (balancedOptimizer_continuous k hcard τ hτ).comp (siteScore_continuous pos)

theorem siteAllocation_relabel {P V X : Type*} [Fintype P] [DecidableEq P] [Fintype X] [Nonempty P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (pos : X→V) (k : ℕ) (hcard : Fintype.card X=Fintype.card P*k) (τ : ℝ) (hτ : 0<τ)
    (v : SiteConfiguration P V) (e : P≃P) :
    (siteAllocation pos k hcard τ hτ (relabelSite e v)).val =
      (siteAllocation pos k hcard τ hτ v).val ∘ e := by
  unfold siteAllocation
  rw [siteScore_relabel,balancedOptimizer_relabel]

#print axioms siteAllocation_continuous
#print axioms siteAllocation_relabel
end KiwiLean.P1a
