import BalancedOrthantPacket
import EqualStepRayPacket
import PolynomialGradeMass

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

theorem fiber_orthant_allowed {σ : Type*} (u a b : σ→₀ℕ) (r : σ) (hr : 0<u r)
    (m : ℕ) (hm : 0<m) (x : σ→ℕ)
    (h : directionProjection u r a=directionProjection u r b) :
    rayAllowed (⇑a) (⇑(m • u)) x ↔ rayAllowed (⇑b) (⇑(m • u)) x := by
  apply ray_allowed_same_fiber
  intro i hi
  have H := (directional_project_eq_iff_collinear u a b r hr).mp h r i
  have hi' : u i=0 := by
    change m*u i=0 at hi
    exact (mul_eq_zero.mp hi).resolve_left hm.ne'
  rw [hi',Nat.cast_zero,zero_mul,mul_eq_zero] at H
  have hNZ : (u r:ℤ)≠0 := by exact_mod_cast hr.ne'
  exact_mod_cast (sub_eq_zero.mp (H.resolve_left hNZ))

theorem direction_orthant_packet_balanced {σ : Type*} (u : σ→₀ℕ) (r : σ) (hr : 0<u r)
    (m : ℕ) (hm : 0<m) (P : MvPolynomial σ ℤ)
    (hP : directionProjectionRing u r P=0) (x : σ→ℕ) :
    ∑ a∈P.support.filter (fun a : σ→₀ℕ => rayAllowed (⇑a) (⇑(m • u)) x),P.coeff a=0 := by
  classical
  let f := directionProjection u r
  let I := P.support.filter (fun a : σ→₀ℕ => rayAllowed (⇑a) (⇑(m • u)) x)
  let J := I.image f
  change ∑ a∈I,P.coeff a = 0
  have he := Finset.sum_fiberwise_eq_sum_filter I J f P.coeff
  rw [Finset.filter_eq_self.mpr (fun a ha => Finset.mem_image_of_mem f ha)] at he
  rw [←he]
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨b,hb,hb'⟩ := Finset.mem_image.mp hz
  have hbA := (Finset.mem_filter.mp hb).2
  have hE : I.filter (fun a => f a=z)=P.support.filter (fun a => f a=z) := by
    ext a
    simp only [I,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hs,_⟩,hf⟩
      exact ⟨hs,hf⟩
    · rintro ⟨hs,hf⟩
      exact ⟨⟨hs,(fiber_orthant_allowed u a b r hr m hm x (hf.trans hb'.symm)).mpr hbA⟩,hf⟩
  rw [hE]
  exact sum_direction_fiber_zero u r P hP z

theorem latticeCoeff_eq_rayIndicator {σ : Type*} [Fintype σ]
    (a v : σ→₀ℕ) (c : ℤ) (x : σ→ℕ) :
    latticeCoeff (weightedEulerRay a v c) x = rayIndicator (⇑a) (⇑v) c x := by
  unfold latticeCoeff rayIndicator
  rw [weightedEulerRay_coeff]
  have H : (⇑(Finsupp.equivFunOnFinite.symm x))=x := Finsupp.equivFunOnFinite.apply_symm_apply x
  rw [H]

theorem directional_orthant_packet_average {σ : Type*} [Fintype σ]
    (u : σ→₀ℕ) (r : σ) (hr : 0<u r) (m : ℕ) (hm : 0<m)
    (P : MvPolynomial σ ℤ) (hP : directionProjectionRing u r P=0)
    (G : MvPowerSeries σ ℤ)
    (hG : G=∑ a∈P.support,weightedEulerRay a (m • u) (P.coeff a)) (x : σ→ℕ) :
    StableBlockAverage (latticeGrade (⇑(m • u))) (orthantGradeSum (latticeCoeff G) x)
      (orthantRayPacketMass P.support (fun a => (⇑a)) (⇑(m • u)) x P.coeff) := by
  classical
  have hg : 0<latticeGrade (⇑(m • u)) := by
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨r,Finset.mem_univ _,by simpa only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id] using Nat.mul_pos hm hr⟩
  have H := balanced_orthant_ray_packet_average P.support (fun a => (⇑a)) (⇑(m • u)) x P.coeff hg
    (direction_orthant_packet_balanced u r hr m hm P hP x)
  have he : latticeCoeff G=(fun y => ∑ a∈P.support,rayIndicator (⇑a) (⇑(m • u)) (P.coeff a) y) := by
    funext y
    rw [hG,latticeCoeff,map_sum]
    exact Finset.sum_congr rfl (fun a _ => latticeCoeff_eq_rayIndicator a (m • u) (P.coeff a) y)
  rw [he]
  exact H

#print axioms directional_orthant_packet_average
end KiwiLean.P3a
