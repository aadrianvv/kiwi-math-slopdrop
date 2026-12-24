module

public import KiwiLean.P26a.StarIdeal

public section

/-!
# Exactness of the polynomial cochains of stars

Take the differential coefficient by coefficient. A nonconstant monomial
only survives on the star of its support, where inserting one of the
support vertices contracts the differential. The constant term uses
reduced cohomology. Reassemble homogeneous primitives by a finite sum.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Stars

open MvPolynomial Chains

variable {V F : Type*} [DecidableEq V] [Fintype V] [Field F] {Δ : Complex V} {k d m : ℕ}

abbrev Cochain (Δ : Complex V) (F : Type*) [Field F] (k : ℕ) :=
  Face Δ k → MvPolynomial V F

@[expose] def Pure (m : ℕ) (c : Cochain Δ F k) : Prop :=
  ∀ t, (c t).IsHomogeneous m

variable (o : V → ℕ)

theorem coefficient (c : Cochain Δ F k) (s : Face Δ (k+1)) (a : V →₀ ℕ) :
    (delta o Δ _ k c s).coeff a = delta o Δ F k (fun t => (c t).coeff a) s := by
  rw [delta_apply, delta_apply, coeff_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← map_intCast (C : F →+* MvPolynomial V F), coeff_C_mul]

variable [HomologyField F]

private theorem solve (inj : Function.Injective o) (h : Δ.SphereHomology d)
    (a : V →₀ ℕ) (ha : k+1 < d ∨ a ≠ 0) (x : Face Δ (k+1) → F)
    (hx : ∀ s, Δ.face (s.val ∪ a.support) → delta o Δ F (k+1) x s = 0) :
    ∃ b : Face Δ k → F, ∀ t, Δ.face (t.val ∪ a.support) → delta o Δ F k b t = x t := by
  by_cases zero : a = 0
  · have eq : delta o Δ F (k+1) x = 0 := by
      funext s
      exact hx s (by simpa [zero] using s.face)
    have mem : x ∈ (delta o Δ F (k+1)).ker := LinearMap.mem_ker.mpr eq
    rw [delta, cochain_exact o F inj h (ha.resolve_right (not_not.mpr zero))] at mem
    obtain ⟨b,hb⟩ := mem
    exact ⟨b,fun t _ => congrFun hb t⟩
  have ne : a.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun e => zero (Finsupp.support_eq_empty.mp e))
  obtain ⟨v,hv⟩ := ne
  refine ⟨contract o v x, fun t ht => ?_⟩
  apply primitive o v inj x t
  · exact Δ.down (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right _ hv,Finset.subset_union_left⟩) ht
  · intro s hs
    apply hx
    rw [hs, Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right _ hv)]
    exact ht

theorem star_exact (inj : Function.Injective o) (h : Δ.SphereHomology d)
    (hk : k+1 < d ∨ 0 < m) (c : Cochain Δ F (k+1)) (pure : Pure m c)
    (zero : ∀ s, delta o Δ _ (k+1) c s ∈ ideal Δ F s.val) :
    ∃ b : Cochain Δ F k, Pure m b ∧ ∀ t, c t - delta o Δ _ k b t ∈ ideal Δ F t.val := by
  classical
  let S := Finset.univ.biUnion (fun s => (c s).support)
  have ex (a : V →₀ ℕ) : ∃ b : Face Δ k → F,
      ∀ t, Δ.face (t.val ∪ a.support) → delta o Δ F k b t = (c t).coeff a := by
    by_cases ha : a ∈ S
    · obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp ha
      have deg : a.degree = m := by
        by_contra hn
        exact (mem_support_iff.mp ht) ((pure t).coeff_eq_zero hn)
      have good : k+1 < d ∨ a ≠ 0 := by
        rcases hk with lt | pos
        · exact Or.inl lt
        · exact Or.inr (fun eq => by rw [eq,map_zero] at deg; omega)
      apply solve o inj h a good
      intro s hs
      rw [← coefficient]
      exact zero s a hs
    · refine ⟨0,fun t _ => ?_⟩
      rw [map_zero,Pi.zero_apply]
      exact (not_not.mp (fun hn => ha (Finset.mem_biUnion.mpr
        ⟨t,Finset.mem_univ _,mem_support_iff.mpr hn⟩))).symm
  choose b hb using ex
  let p : Cochain Δ F k := fun s => ∑ a ∈ S, monomial a (b a s)
  refine ⟨p,?_,?_⟩
  · intro t
    apply IsHomogeneous.sum
    intro a ha
    obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp ha
    exact isHomogeneous_monomial _ (by
      by_contra hn
      exact (mem_support_iff.mp hs) ((pure s).coeff_eq_zero hn))
  · intro t a ht
    change (c t).coeff a - (delta o Δ (MvPolynomial V F) k p t).coeff a = 0
    rw [coefficient, sub_eq_zero]
    have coeff (s : Face Δ k) : (p s).coeff a = if a ∈ S then b a s else 0 := by
      simp only [p, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    by_cases ha : a ∈ S
    · simp only [coeff,ite_eq_left ha]
      exact (hb a t ht).symm
    · simp only [coeff,ite_eq_right ha]
      change _ = delta o Δ F k 0 t
      rw [map_zero,Pi.zero_apply]
      by_contra hn
      exact ha (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,mem_support_iff.mpr hn⟩)

#print axioms star_exact

end KiwiLean.P26a.FaceRing.Stars
