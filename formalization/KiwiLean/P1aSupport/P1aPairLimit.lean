module

public import KiwiLean.P1aSupport.P1aLimitSeparation
public import KiwiLean.P1aSupport.P1aLimitMass

@[expose] public section

namespace KiwiLean.P1a
open Filter Set Metric
open scoped Topology RealInnerProductSpace BigOperators

/-- Pairwise approximate projection order separates the two support sets
in the limit. No choice of finite-stage affine offsets is needed. -/
theorem limit_projection_order
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A B : Set V) (hA : A.Nonempty) (hB : B.Nonempty)
    (u : ℕ→V) (ε : ℕ→ℝ) (hu : ∀ n,‖u n‖=1) (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ x∈A,∀ y∈B,∀ᶠ n in atTop,⟪u n,y⟫≤⟪u n,x⟫+ε n) :
    ∃ (φ : V→ₗ[ℝ] ℝ) (b : ℝ), φ≠0 ∧
      (∀ x∈A,b≤φ x) ∧ (∀ y∈B,φ y≤b) := by
  obtain ⟨v,hv,s,hs,hlim⟩ := (isCompact_sphere (0:V) 1).tendsto_subseq
    (fun n => by simpa [dist_zero_right] using hu n)
  have hn : ‖v‖=1 := by simpa [dist_zero_right] using hv
  let φ : V→ₗ[ℝ] ℝ := (innerSL ℝ v).toLinearMap
  have hφ : φ≠0 := by
    intro he
    have H := congrArg (fun f : V→ₗ[ℝ] ℝ => f v) he
    change ⟪v,v⟫=0 at H
    rw [real_inner_self_eq_norm_sq,hn] at H
    norm_num at H
  have hE := hε.comp hs.tendsto_atTop
  have hab (x : V) (hx : x∈A) (y : V) (hy : y∈B) : φ y≤φ x := by
    have hX : Tendsto (fun n => ⟪u (s n),x⟫) atTop (𝓝 ⟪v,x⟫) :=
      hlim.inner tendsto_const_nhds
    have hY : Tendsto (fun n => ⟪u (s n),y⟫) atTop (𝓝 ⟪v,y⟫) :=
      hlim.inner tendsto_const_nhds
    have H := hs.tendsto_atTop.eventually (h x hx y hy)
    change ⟪v,y⟫≤⟪v,x⟫
    simpa only [add_zero] using le_of_tendsto_of_tendsto hY (hX.add hE) H
  obtain ⟨x,hx⟩ := hA
  have hb : BddAbove (φ '' B) := ⟨φ x,by rintro _ ⟨y,hy,rfl⟩; exact hab x hx y hy⟩
  refine ⟨φ,sSup (φ '' B),hφ,?_,?_⟩
  · intro z hz
    exact csSup_le (hB.image _) (by rintro _ ⟨y,hy,rfl⟩; exact hab z hz y hy)
  · intro y hy
    exact le_csSup hb ⟨y,hy,rfl⟩

theorem partition_of_approximate_pair_order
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
    (hsep : ∀ l m : P,l≠m → ∃ u : ℕ→V, (∀ n,‖u n‖=1) ∧
      ∀ n x y,0<mass n l x → 0<mass n m y → ⟪u n,y.val⟫≤⟪u n,x.val⟫+ε n) :
    ∃ assign : Point X → P,
      (∀ l,(assignedCell assign l).card=k ∧ d≤((assignedCell assign l).image col).card) ∧
      ∀ l m : P, l≠m →
        Disjoint (convexHull ℝ (assignedCell assign l : Set V))
          (convexHull ℝ (assignedCell assign m : Set V)) := by
  obtain ⟨M,s,hs,hlim,hM,hPt,hCe,hCa⟩ :=
    limit_point_proportions (fun x : Point X => col x.val) d k mass err hm hpoint hcell herr hcap
  apply partition_from_limit X col hGP d k hd hdk M hM hPt hCe hCa
  intro l m hlm
  obtain ⟨u,hu,ho⟩ := hsep l m hlm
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
  obtain ⟨φ,c,hφ,hl,hr⟩ := limit_projection_order (S l) (S m) (hS l) (hS m)
    (u ∘ s) (ε ∘ s) (fun n => hu (s n)) (hε.comp hs.tendsto_atTop)
    (by rintro _ ⟨x,rfl,hx⟩ _ ⟨y,rfl,hy⟩
        filter_upwards [H l x hx,H m y hy] with n hn hm
        exact ho (s n) x y hn hm)
  exact ⟨φ,c,hφ,fun x hx => hl _ ⟨x,rfl,hx⟩,fun x hx => hr _ ⟨x,rfl,hx⟩⟩

#print axioms partition_of_approximate_pair_order
end KiwiLean.P1a
