import KiwiLean.R405.DividedOrbifoldWeight
import KiwiLean.R405.GoodWeights

namespace KiwiLean.R405
open Set Function
noncomputable section
variable {X Y K : Type*} [Fintype K]

private theorem marked_subset {b m : Y → ℕ} (h : WeightDvd b m) :
    marks b ⊆ marks m := by
  intro y hy H
  exact hy (Nat.dvd_one.mp (H ▸ h y))

private theorem weight_const_on_small {b m : Y → ℕ} (hb : GoodWeight b)
    (hbf : (marks b).Finite) (hmf : (marks m).Finite)
    (hbm : WeightDvd b m) (hm2 : (marks m).ncard ≤ 2) :
    ∀ x ∈ marks m, ∀ y ∈ marks m, b x = b y := by
  have hs := marked_subset hbm
  by_cases hn : (marks b).Nonempty
  · have hp := (Set.ncard_pos hbf).2 hn
    have htwo : 2 ≤ (marks b).ncard := by have H := hb.1; omega
    have eq := Set.eq_of_subset_of_ncard_le hs (hm2.trans htwo) hmf
    intro x hx y hy
    exact hb.2 ((Set.ncard_le_ncard hs hmf).trans hm2) x (eq.symm ▸ hx) y (eq.symm ▸ hy)
  · intro x _ y _
    have h1 (z : Y) : b z = 1 := by by_contra H; exact hn ⟨z,H⟩
    rw [h1,h1]

private theorem symm_self_dvd (act : K → X → X) (v : X → ℕ)
    (hself : ∀ x, ∃ k, act k x = x) (x : X) :
    v x ∣ symmetrizedWeight act v x := by
  obtain ⟨k,hk⟩ := hself x
  have H := Finset.dvd_lcm (s:=Finset.univ) (f:=fun i => v (act i x)) (Finset.mem_univ k)
  rwa [hk] at H

/-- Symmetrization of the divided pullback cannot violate goodness in the
small-support cases. In fact if the enlarged downstairs support has at most
two points, the downstairs weight is unchanged. The proof does not need
individual singleton-fiber choices. -/
theorem small_symmetrized_descent_equal (π : X → Y) (act : K → X → X)
    (b m m' : Y → ℕ) (hs : Surjective π) (hself : ∀ x, ∃ k, act k x = x)
    (hb : GoodWeight b) (hbf : (marks b).Finite)
    (hm : GoodWeight m) (hmf : (marks m).Finite) (hm'f : (marks m').Finite)
    (hbm : WeightDvd b m) (hmm' : WeightDvd m m')
    (hfactor : ∀ x, m' (π x) = b (π x) * symmetrizedWeight act (dividedWeight π b m) x)
    (hm'2 : (marks m').ncard ≤ 2) : m' = m := by
  let v := dividedWeight π b m
  have hsub := marked_subset hmm'
  have hm2 := (Set.ncard_le_ncard hsub hm'f).trans hm'2
  have hov (x : X) (hx : π x ∉ marks m) : v x = 1 := by
    have hm1 : m (π x) = 1 := by by_contra H; exact hx H
    have hb1 : b (π x) = 1 := Nat.dvd_one.mp (hm1 ▸ hbm (π x))
    simp [v,dividedWeight,hm1,hb1]
  by_cases hn : (marks m).Nonempty
  · obtain ⟨y,hy⟩ := hn
    have htwo : 2 ≤ (marks m).ncard := by
      have hp := (Set.ncard_pos hmf).2 ⟨y,hy⟩
      have H := hm.1
      omega
    have heq := Set.eq_of_subset_of_ncard_le hsub (hm'2.trans htwo) hm'f
    have hvc : ∀ x : X, π x ∈ marks m → v x = m y / b y := by
      intro x hx
      unfold v dividedWeight
      rw [hm.2 hm2 _ hx _ hy,weight_const_on_small hb hbf hmf hbm hm2 _ hx _ hy]
    have hno : ∀ x : X, π x ∉ marks m → symmetrizedWeight act v x = 1 := by
      intro x hx
      have h1 : m' (π x) = 1 := by
        by_contra H
        exact hx (heq.symm ▸ H)
      have H : symmetrizedWeight act v x ∣ m' (π x) := by
        rw [hfactor x]
        exact dvd_mul_left _ _
      exact Nat.dvd_one.mp (h1 ▸ H)
    have V : symmetrizedWeight act v = v :=
      equal_orders_no_new_marks act v (π ⁻¹' marks m) (m y/b y) hvc hov hself hno
    apply descended_eq_of_divided_eq π b m m' hs hbm
    intro x
    rw [hfactor,V]
  · have hV : symmetrizedWeight act v = v := by
      funext x
      rw [hov x (fun H => hn ⟨_,H⟩)]
      apply Nat.dvd_one.mp
      unfold symmetrizedWeight
      apply Finset.lcm_dvd
      intro k _
      rw [hov (act k x) (fun H => hn ⟨_,H⟩)]
    apply descended_eq_of_divided_eq π b m m' hs hbm
    intro x
    rw [hfactor,hV]

/-- Once a symmetrized weight has genuinely descended through π, maximality
forces it to equal the original divided pullback. This is the K-invariance
step in the algebraic Jordan-curve rigidity argument. -/
theorem maximal_divided_weight_invariant (π : X → Y) (act : K → X → X)
    (R : K → K ≃ K) (τ : K ≃ K) (g : Y → Y) (G : X → X)
    (b m m' e : Y → ℕ) (E : X → ℕ)
    (hs : Surjective π) (hπ : ∀ x, π (G x) = g (π x))
    (hself : ∀ x, ∃ k, act k x = x)
    (hact : ∀ i j x, act i (act j x) = act (R j i) x)
    (hG : ∀ k x, G (act k x) = act (τ k) (G x))
    (hE : ∀ k x, E (act k x) = E x)
    (hdeg : ∀ x, e (π x) * b (π x) = E x * b (π (G x)))
    (hb : ∀ y, 0 < b y) (hbg : GoodWeight b) (hbf : (marks b).Finite)
    (hm : Admissible g e m) (hm'f : (marks m').Finite)
    (hbm : WeightDvd b m)
    (hmax : ∀ u, Admissible g e u → WeightDvd u m)
    (hfactor : ∀ x, m' (π x) = b (π x) * symmetrizedWeight act (dividedWeight π b m) x) :
    ∀ k x, dividedWeight π b m (act k x) = dividedWeight π b m x := by
  let v := dividedWeight π b m
  have hv := divided_compatible π g G b m e E hπ hb hbm hm.2.2.2 hdeg
  have hv' := symmetrized_compatible act τ G E v hG hE hv
  have hmm' : WeightDvd m m' := by
    intro y
    obtain ⟨x,rfl⟩ := hs y
    rw [← divided_weight_factor π hbm x,hfactor]
    exact Nat.mul_dvd_mul_left _ (symm_self_dvd act v hself x)
  have hc' := descended_compatible π g G b m' e E _ hs hπ hfactor hv' hdeg
  have hm'p (y : Y) : 0 < m' y := by
    obtain ⟨x,rfl⟩ := hs y
    rw [hfactor]
    apply Nat.mul_pos (hb _)
    apply Nat.pos_of_ne_zero
    unfold symmetrizedWeight
    apply Finset.lcm_ne_zero_iff.mpr
    intro k _ hz
    have H := divided_weight_factor π hbm (act k x)
    change v (act k x) = 0 at hz
    change b (π (act k x))*v (act k x) = m (π (act k x)) at H
    rw [hz,mul_zero] at H
    exact (Nat.ne_of_gt (hm.1 _)) H.symm
  have hgood : GoodWeight m' := by
    by_cases H : (marks m').ncard ≤ 2
    · rw [small_symmetrized_descent_equal π act b m m' hs hself hbg hbf hm.2.2.1 hm.2.1 hm'f hbm hmm' hfactor H]
      exact hm.2.2.1
    · constructor
      · omega
      · intro H'; exact (H H').elim
  have hm'm := hmax m' ⟨hm'p,hm'f,hgood,hc'⟩
  have hsame : m'=m := funext fun y => Nat.dvd_antisymm (hm'm y) (hmm' y)
  have hV (x : X) : symmetrizedWeight act v x = v x := by
    have H := hfactor x
    rw [hsame,← divided_weight_factor π hbm x] at H
    exact (Nat.eq_of_mul_eq_mul_left (hb _) H).symm
  intro k x
  change v (act k x) = v x
  rw [← hV (act k x),← hV x]
  exact symmetrized_invariant act v R hact k x

#print axioms small_symmetrized_descent_equal
#print axioms maximal_divided_weight_invariant
end
end KiwiLean.R405
