module

public import KiwiLean.P1aSupport.P1aLimitMass
public import KiwiLean.P1aSupport.P1aLimitSeparation

@[expose] public section

namespace KiwiLean.P1a
open Filter Set
open scoped BigOperators Topology RealInnerProductSpace

/-- An abstract compactness-and-rounding endpoint for the smoothed proof.
The only geometric data required are approximate separators for point
balls with positive intersection mass in each cell. -/
theorem partition_of_approximate_proportions
    {V P C : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype C] [DecidableEq C]
    (X : Finset V) (col : V→C) (hGP : InGeneralPosition X)
    (d k : ℕ) (hd : 0<d) (hdk : d≤k)
    (mass : ℕ → P → Point X → ℝ) (err ε : ℕ→ℝ)
    (hm : ∀ n l x,0≤mass n l x ∧ mass n l x≤1)
    (hpoint : ∀ n x,∑ l,mass n l x=1)
    (hcell : ∀ l,Tendsto (fun n => ∑ x,mass n l x) atTop (𝓝 (k:ℝ)))
    (herr : Tendsto err atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hcap : ∀ n l,(d:ℝ)≤cappedMass (colorMass (fun x : Point X => col x.val) (mass n l))+err n)
    (hsep : ∀ l m : P,l≠m → ∃ (u : ℕ→V) (b : ℕ→ℝ),
      (∀ n,‖u n‖=1) ∧
      (∀ n x, 0<mass n l x → b n≤⟪u n,x.val⟫+ε n) ∧
      (∀ n x, 0<mass n m x → ⟪u n,x.val⟫≤b n+ε n)) :
    ∃ assign : Point X → P,
      (∀ l,(assignedCell assign l).card=k ∧ d≤((assignedCell assign l).image col).card) ∧
      ∀ l m : P, l≠m →
        Disjoint (convexHull ℝ (assignedCell assign l : Set V))
          (convexHull ℝ (assignedCell assign m : Set V)) := by
  obtain ⟨M,s,hs,hlim,hM,hPt,hCe,hCa⟩ :=
    limit_point_proportions (fun x : Point X => col x.val) d k mass err hm hpoint hcell herr hcap
  apply partition_from_limit X col hGP d k hd hdk M hM hPt hCe hCa
  intro l m hlm
  obtain ⟨u,b,hu,hL,hR⟩ := hsep l m hlm
  let S (i : P) : Set V := {z | ∃ x : Point X, x.val=z ∧ 0<M i x}
  have hS (i : P) : (S i).Nonempty := by
    have H : 0<∑ x,M i x := by rw [hCe]; exact_mod_cast (hd.trans_le hdk)
    have hex : ∃ x,0<M i x := by
      by_contra! h
      exact (not_lt_of_ge (Finset.sum_nonpos (fun x _ => h x))) H
    obtain ⟨x,hx⟩ := hex
    exact ⟨x.val,x,rfl,hx⟩
  have H (i : P) (x : Point X) (hx : 0<M i x) : ∀ᶠ n in atTop, 0<mass (s n) i x :=
    (hlim i x).eventually_const_lt hx
  obtain ⟨φ,c,hφ,hl,hr⟩ := limit_support_separation (S l) (S m) (hS l) (hS m)
    (u ∘ s) (b ∘ s) (ε ∘ s) (fun n => hu (s n)) (hε.comp hs.tendsto_atTop)
    (by rintro _ ⟨x,rfl,hx⟩; filter_upwards [H l x hx] with n hn; exact hL (s n) x hn)
    (by rintro _ ⟨x,rfl,hx⟩; filter_upwards [H m x hx] with n hn; exact hR (s n) x hn)
  exact ⟨φ,c,hφ,fun x hx => hl _ ⟨x,rfl,hx⟩,fun x hx => hr _ ⟨x,rfl,hx⟩⟩

#print axioms partition_of_approximate_proportions
end KiwiLean.P1a
