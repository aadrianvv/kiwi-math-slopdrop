import EulerPeriodicCells
import AffineCellsDisjointRays

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

theorem finite_disjoint_residue_rays_lift {σ : Type*} [Fintype σ] (m : ℕ) (hm : 0<m)
    (e : (σ→ℕ)→ℤ)
    (h : ∀ a : ResGrid σ m,∃ R : Finset ((σ→ℕ) × (σ→ℕ)),
      (∀ x,e (natResidueGrid (fun i => (a i).val) m x)≠0 ↔
        ∃ ray∈R,∃ k : ℕ,x=ray.1+k • ray.2) ∧
        (∀ ray∈R,∀ k : ℕ,e (natResidueGrid (fun i => (a i).val) m (ray.1+k • ray.2))=
          e (natResidueGrid (fun i => (a i).val) m ray.1)) ∧
      (∀ p∈R,∀ q∈R,∀ x,onLatticeRay p.1 p.2 x → onLatticeRay q.1 q.2 x → p=q)) :
    ∃ R : Finset ((σ→ℕ) × (σ→ℕ)), (∀ x,e x≠0 ↔
       ∃ ray∈R,∃ k : ℕ,x=ray.1+k • ray.2) ∧
       (∀ ray∈R,∀ k : ℕ,e (ray.1+k • ray.2)=e ray.1) ∧
      (∀ p∈R,∀ q∈R,∀ x,onLatticeRay p.1 p.2 x → onLatticeRay q.1 q.2 x → p=q) := by
  classical
  choose T hT hh hunique using h
  let g (a : ResGrid σ m) := natResidueGrid (fun i => (a i).val) m
  let f (a : ResGrid σ m) (p : (σ→ℕ) × (σ→ℕ)) : (σ→ℕ) × (σ→ℕ) :=
    (g a p.1,m • p.2)
  have he (a : ResGrid σ m) (p : (σ→ℕ) × (σ→ℕ)) (k : ℕ) :
      g a (p.1+k • p.2)=(f a p).1+k • (f a p).2 := by
    funext j
    change (a j).val+m*(p.1 j+k*p.2 j)=(a j).val+m*p.1 j+k*(m*p.2 j)
    ring
  refine ⟨Finset.univ.biUnion (fun a => (T a).image (f a)),?_,?_,?_⟩
  · intro x
    constructor
    · intro hx
      let a : ResGrid σ m := fun i => ⟨x i%m,Nat.mod_lt _ hm⟩
      let y : σ→ℕ := fun i => x i/m
      have hy : g a y=x := funext (fun i => Nat.mod_add_div (x i) m)
      rw [←hy] at hx
      obtain ⟨p,hp,k,hk⟩ := (hT a y).mp hx
      refine ⟨f a p,Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_image_of_mem _ hp⟩,k,?_⟩
      rw [←he,←hk,hy]
    · rintro ⟨p,hp,k,rfl⟩
      obtain ⟨a,_,H⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp H
      rw [←he]
      exact (hT a _).mpr ⟨q,hq,k,rfl⟩
  · intro p hp k
    obtain ⟨a,_,H⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp H
    rw [←he]
    exact hh a q hq k
  · intro p hp q hq x hpx hqx
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k,hk⟩ := hpx
    obtain ⟨l,hl⟩ := hqx
    rw [←he] at hk hl
    have H := hk.symm.trans hl
    have res (c : ResGrid σ m) (z : σ→ℕ) (i : σ) : (g c z i)%m=(c i).val := by
      change ((c i).val+m*z i)%m=(c i).val
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (c i).isLt]
    have hab : a=b := by
      funext i
      exact Fin.ext ((res a _ i).symm.trans ((congrArg (·%m) (congrFun H i)).trans (res b _ i)))
    subst b
    have He := natResidueGrid_injective (fun i => (a i).val) m hm H
    exact congrArg (f a) (hunique a P hP Q hQ _ ⟨k,rfl⟩ ⟨l,He⟩)

theorem periodic_affine_support_is_disjoint_rays {σ : Type*} [Fintype σ]
    (e : (σ→ℕ)→ℤ) (M : ℝ) (hM : ∀ x, |(e x:ℝ)|≤M)
    (hs : SubquadraticSupport e) (f : (σ→ℤ)→ℚ)
    (hf : IsPeriodicAffineCellFn f) (he : ∀ x : σ→ℕ,f (fun i => (x i:ℤ))=(e x:ℚ)) :
    ∃ R : Finset ((σ→ℕ) × (σ→ℕ)), (∀ x,e x≠0 ↔
        ∃ ray∈R,∃ k : ℕ,x=ray.1+k • ray.2) ∧
      (∀ ray∈R,∀ k : ℕ,e (ray.1+k • ray.2)=e ray.1) ∧
      (∀ p∈R,∀ q∈R,∀ x,onLatticeRay p.1 p.2 x → onLatticeRay q.1 q.2 x → p=q) := by
  obtain ⟨m,hm,hf⟩ := hf
  apply finite_disjoint_residue_rays_lift m hm e
  intro a
  let g := natResidueGrid (fun i => (a i).val) m
  exact affineCells_disjoint_lattice_rays (e ∘ g) M (fun x => hM (g x))
    (subquadratic_support_residue_grid e _ m hm hs) _ (hf a) (fun x => by
      have h := he (g x)
      simp only [g,natResidueGrid,Nat.cast_add,Nat.cast_mul,resVal] at h ⊢
      exact h)

theorem euler_binomial_support_is_disjoint_rays {σ : Type*} [Fintype σ]
    (E : MvPowerSeries σ ℤ) (e : (σ→ℕ)→ℤ)
    (he : ∀ x,e x=coeff (Finsupp.equivFunOnFinite.symm x) E)
    (L : Multiset (σ→₀ℕ)) (hL : ∀ u∈L,u≠0) (P : MvPolynomial σ ℤ)
    (h : ((binomialDenom L : MvPolynomial σ ℤ):MvPowerSeries σ ℤ)*E=P)
    (M : ℝ) (hM : ∀ x, |(e x:ℝ)|≤M) (hs : SubquadraticSupport e) :
    ∃ R : Finset ((σ→ℕ) × (σ→ℕ)), (∀ x,e x≠0 ↔
        ∃ ray∈R,∃ k : ℕ,x=ray.1+k • ray.2) ∧
      (∀ ray∈R,∀ k : ℕ,e (ray.1+k • ray.2)=e ray.1) ∧
      (∀ p∈R,∀ q∈R,∀ x,onLatticeRay p.1 p.2 x → onLatticeRay q.1 q.2 x → p=q) := by
  apply periodic_affine_support_is_disjoint_rays e M hM hs (coeffZeroExt E)
  · rw [Euler_eq_polynomial_mul_rays L hL P E h]
    exact polynomial_times_rays_periodic_cells P L hL
  · intro x
    have H : (fun i => (x i:ℤ))=latticeToInt (Finsupp.equivFunOnFinite.symm x) := by
      funext i
      simp [latticeToInt]
    rw [H,coeffZeroExt_at_nat,he]

#print axioms euler_binomial_support_is_disjoint_rays
end KiwiLean.P3a
