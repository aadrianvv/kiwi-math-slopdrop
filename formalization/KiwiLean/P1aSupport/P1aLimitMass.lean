module

public import KiwiLean.P1aSupport.P1aRounding
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

namespace KiwiLean.P1a
open Filter Set
open scoped BigOperators Topology

/-- A finite collection of point-to-cell proportions has a common
convergent subsequence. The exact point, cell and color conditions
hold in the limit when their errors tend to zero. -/
theorem limit_point_proportions {X P C : Type*} [Fintype X] [Fintype P]
    [Fintype C] [DecidableEq C]
    (color : X→C) (d k : ℕ) (u : ℕ → P → X → ℝ) (err : ℕ→ℝ)
    (hu : ∀ n l x,0≤u n l x ∧ u n l x≤1)
    (hpoint : ∀ n x,∑ l,u n l x=1)
    (hcell : ∀ l,Tendsto (fun n => ∑ x,u n l x) atTop (𝓝 (k:ℝ)))
    (herr : Tendsto err atTop (𝓝 0))
    (hcap : ∀ n l,(d:ℝ)≤cappedMass (colorMass color (u n l))+err n) :
    ∃ (mass : P → X → ℝ) (s : ℕ→ℕ), StrictMono s ∧
      (∀ l x,Tendsto (fun n => u (s n) l x) atTop (𝓝 (mass l x))) ∧
      (∀ l x,0≤mass l x) ∧ (∀ x,∑ l,mass l x=1) ∧
      (∀ l,∑ x,mass l x=k) ∧ (∀ l,(d:ℝ)≤cappedMass (colorMass color (mass l))) := by
  classical
  let K : Set (P→X→ℝ) := {m | ∀ l x, m l x∈Icc 0 1}
  have hk : IsCompact K := isCompact_pi_infinite (fun _ => isCompact_pi_infinite fun _ => isCompact_Icc)
  have hK (n : ℕ) : u n∈K := hu n
  obtain ⟨mass,hm,s,hs,hlim⟩ := hk.tendsto_subseq hK
  have H (l : P) (x : X) : Tendsto (fun n => u (s n) l x) atTop (𝓝 (mass l x)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim l) x
  refine ⟨mass,s,hs,H,fun l x => (hm l x).1,?_,?_,?_⟩
  · intro x
    have Hsum : Tendsto (fun n => ∑ l,u (s n) l x) atTop (𝓝 (∑ l,mass l x)) :=
      tendsto_finsetSum _ (fun l _ => H l x)
    exact tendsto_nhds_unique Hsum (by simpa only [hpoint] using tendsto_const_nhds)
  · intro l
    have Hsum : Tendsto (fun n => ∑ x,u (s n) l x) atTop (𝓝 (∑ x,mass l x)) :=
      tendsto_finsetSum _ (fun x _ => H l x)
    exact tendsto_nhds_unique Hsum ((hcell l).comp hs.tendsto_atTop)
  · intro l
    have Hc (i : C) : Tendsto (fun n => colorMass color (u (s n) l) i) atTop
        (𝓝 (colorMass color (mass l) i)) :=
      tendsto_finsetSum _ (fun x _ => H l x)
    have Hcap : Tendsto (fun n => cappedMass (colorMass color (u (s n) l))) atTop
        (𝓝 (cappedMass (colorMass color (mass l)))) :=
      tendsto_finsetSum _ (fun i _ => (Hc i).min tendsto_const_nhds)
    simpa only [add_zero] using ge_of_tendsto
      (Hcap.add (herr.comp hs.tendsto_atTop)) (Eventually.of_forall (fun n => hcap (s n) l))

#print axioms limit_point_proportions
end KiwiLean.P1a
