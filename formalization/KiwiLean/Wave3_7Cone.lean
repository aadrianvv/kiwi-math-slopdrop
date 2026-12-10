import KiwiLean.Wave3_7Graft
import Mathlib.Analysis.Convex.Combination

/-! The truncated corner and its section have integral vertices whenever
the truncation level is a common multiple of the heights of the lattice rays. -/
namespace KiwiLean.Wave3_7
open Set

section IntegralTruncation
open Finset
variable {I J : Type*} [Fintype I]

/-- A translated cone given by nonnegative combinations of its lattice rays. -/
def latticeRayCone (apex : J → ℤ) (ray : I → J → ℤ) : Set (J → ℝ) :=
  {x | ∃ t : I → ℝ, (∀ i, 0 ≤ t i) ∧ x = castPoint apex + ∑ i, t i • castPoint (ray i)}

private theorem latticeRayCone_convex (apex : J → ℤ) (ray : I → J → ℤ) :
    Convex ℝ (latticeRayCone apex ray) := by
  rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩ A B hA hB hAB
  refine ⟨fun i => A*t i+B*u i,fun i => add_nonneg (mul_nonneg hA (ht i)) (mul_nonneg hB (hu i)),?_⟩
  simp only [add_smul,mul_smul,sum_add_distrib,← smul_sum,smul_add]
  have h : A • castPoint apex + B • castPoint apex = castPoint apex := by
    rw [← add_smul,hAB,one_smul]
  calc
    _ = (A • castPoint apex + B • castPoint apex) +
        (A • ∑ i, t i • castPoint (ray i)) + (B • ∑ i, u i • castPoint (ray i)) := by abel
    _ = _ := by rw [h,add_assoc]

private theorem integral_of_lattice_vertices (v : I → J → ℤ) :
    IsIntegralPolytope (convexHull ℝ (Set.range fun i => castPoint (v i))) := by
  classical
  refine ⟨univ.image v,?_⟩
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨v i, by simp,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨i,rfl⟩

/-- If the cutting height is an integral multiple of each ray height,
both the removed corner and the truncation face have integral vertices.
The rays need not form a unimodular basis for this conclusion. -/
theorem integral_cone_truncation (apex : J → ℤ) (ray : I → J → ℤ)
    (h : (J → ℝ) →ₗ[ℝ] ℝ) (H : ℝ) (hH : 0 < H)
    (m : I → ℕ) (hm : ∀ i, (m i : ℝ) * h (castPoint (ray i)) = H) :
    IsIntegralPolytope (graftCorner h (latticeRayCone apex ray) (h (castPoint apex)+H)) ∧
      IsIntegralPolytope (graftSection h (latticeRayCone apex ray) (h (castPoint apex)+H)) := by
  classical
  let V (i : I) := apex + (m i) • ray i
  let V' : Option I → J → ℤ := fun i => i.elim apex V
  have hmp (i : I) : (m i : ℝ) ≠ 0 := by
    intro hz
    exact hH.ne' (by simpa [hz] using (hm i).symm)
  have he (i : I) : castPoint (V i) = castPoint apex + (m i : ℝ) • castPoint (ray i) := by
    funext j
    simp [V,castPoint,nsmul_eq_mul]
  have hmem (i : I) : castPoint (V i) ∈ latticeRayCone apex ray := by
    refine ⟨fun j => if j = i then m i else 0,fun j => ?_,?_⟩
    · dsimp only
      split_ifs <;> positivity
    · simp [he,ite_smul]
  have hlevel (i : I) : h (castPoint (V i)) = h (castPoint apex)+H := by
    rw [he,map_add,map_smul,smul_eq_mul,hm]
  have ha : castPoint apex ∈ latticeRayCone apex ray := ⟨fun _ => 0,fun _ => le_rfl,by simp⟩
  have combo {x : J → ℝ} (t : I → ℝ)
      (hx : x = castPoint apex + ∑ i, t i • castPoint (ray i)) :
      let u (i : I) := t i / (m i : ℝ)
      (∑ i, u i)*H = h x - h (castPoint apex) ∧
      (∑ i, u i • castPoint (V i)) =
        (∑ i, u i) • castPoint apex + (x - castPoint apex) := by
    intro u
    have hu (i : I) : u i * (m i : ℝ) = t i := div_mul_cancel₀ _ (hmp i)
    constructor
    · rw [hx,map_add,add_sub_cancel_left,map_sum,Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      rw [← hm i,← mul_assoc,hu,map_smul,smul_eq_mul]
    · rw [hx,add_sub_cancel_left]
      simp only [he,smul_add,smul_smul,sum_add_distrib,sum_smul,hu]
  have positive (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (i : I) : 0 ≤ t i / (m i : ℝ) :=
    div_nonneg (ht i) (Nat.cast_nonneg _)
  let Htop := h (castPoint apex)+H
  have eqCorner : graftCorner h (latticeRayCone apex ray) Htop =
      convexHull ℝ (Set.range fun i => castPoint (V' i)) := by
    apply Set.Subset.antisymm
    · rintro x ⟨⟨t,ht,hx⟩,hle⟩
      let u (i : I) := t i / (m i : ℝ)
      obtain ⟨hs,hw⟩ := combo t hx
      have hsum : ∑ i, u i ≤ 1 := by
        apply le_of_mul_le_mul_right _ hH
        linarith only [hs,(show h x ≤ h (castPoint apex)+H from hle)]
      let w : Option I → ℝ := fun i => i.elim (1-∑ j, u j) u
      apply mem_convexHull_of_exists_fintype w (fun i => castPoint (V' i))
      · intro i
        cases i with
        | none => exact sub_nonneg.mpr hsum
        | some i => exact positive t ht i
      · simp [Fintype.sum_option,w]
      · intro i
        exact mem_range_self i
      · simp only [Fintype.sum_option,w,V',Option.elim_none,Option.elim_some]
        rw [hw]
        module
    · refine convexHull_min ?_ ((latticeRayCone_convex apex ray).inter (convex_halfSpace_le h.isLinear Htop))
      rintro x ⟨i,rfl⟩
      cases i with
      | none => exact ⟨ha,le_add_of_nonneg_right hH.le⟩
      | some i => exact ⟨hmem i,(hlevel i).le⟩
  have eqSection : graftSection h (latticeRayCone apex ray) Htop =
      convexHull ℝ (Set.range fun i => castPoint (V i)) := by
    apply Set.Subset.antisymm
    · rintro x ⟨⟨t,ht,hx⟩,hle⟩
      let u (i : I) := t i / (m i : ℝ)
      obtain ⟨hs,hw⟩ := combo t hx
      have hsum : ∑ i, u i = 1 := by
        apply mul_right_cancel₀ hH.ne'
        linarith only [hs,(show h x = h (castPoint apex)+H from hle)]
      apply mem_convexHull_of_exists_fintype u (fun i => castPoint (V i)) (positive t ht) hsum
        (fun i => mem_range_self i)
      rw [hw,hsum,one_smul,add_sub_cancel]
    · have hPlane : Convex ℝ {x | h x = Htop} := by
        convert (convex_halfSpace_le h.isLinear Htop).inter (convex_halfSpace_ge h.isLinear Htop) using 1
        ext x
        exact eq_iff_le_not_lt.trans (by simp [not_lt])
      refine convexHull_min ?_ ((latticeRayCone_convex apex ray).inter hPlane)
      rintro x ⟨i,rfl⟩
      exact ⟨hmem i,hlevel i⟩
  rw [eqCorner,eqSection]
  exact ⟨integral_of_lattice_vertices V',integral_of_lattice_vertices V⟩

/-- A positive integer truncation offset can be chosen above any prescribed
threshold when every ray has positive integral height. -/
theorem exists_integral_cone_truncation (apex : J → ℤ) (ray : I → J → ℤ)
    (h : (J → ℝ) →ₗ[ℝ] ℝ) (d : I → ℕ) (hd : ∀ i, 0 < d i)
    (hheight : ∀ i, h (castPoint (ray i)) = (d i : ℝ)) (T : ℝ) :
    ∃ H : ℕ, T < (H : ℝ) ∧ 0 < H ∧
      IsIntegralPolytope (graftCorner h (latticeRayCone apex ray) (h (castPoint apex)+H)) ∧
      IsIntegralPolytope (graftSection h (latticeRayCone apex ray) (h (castPoint apex)+H)) := by
  classical
  let D := ∏ i, d i
  have hp : 0 < D := prod_pos (fun i _ => hd i)
  obtain ⟨N,hN⟩ := exists_nat_gt (max T 0)
  have hn : 0 < N := by
    exact_mod_cast (le_max_right T 0).trans_lt hN
  let H := N*D
  have hb : N ≤ H := by calc
    _ = N*1 := by rw [Nat.mul_one]
    _ ≤ _ := Nat.mul_le_mul_left N hp
  have hH : 0 < H := hn.trans_le hb
  refine ⟨H,lt_of_lt_of_le ((le_max_left T 0).trans_lt hN) (Nat.cast_le.mpr hb),hH,?_⟩
  apply integral_cone_truncation apex ray h H (Nat.cast_pos.mpr hH) (fun i => H/d i)
  intro i
  have hD : d i ∣ D := dvd_prod_of_mem d (mem_univ i)
  have hNm : d i ∣ H := dvd_mul_of_dvd_right hD N
  rw [hheight]
  exact_mod_cast Nat.div_mul_cancel hNm

/-- Apply the local graft at a host vertex where the neighborhood below the
truncation plane agrees with the translated ray cone. This proves the integral
vertex presentations needed for the corner and section. -/
theorem graft_polynomial_correction_of_cone [Fintype J]
    (apex : J → ℤ) (ray : I → J → ℤ) (h : (J → ℝ) →ₗ[ℝ] ℝ)
    {P R P₀ : Set (J → ℝ)} {a : ℝ} (H : ℝ) (hH : 0 < H)
    (m : I → ℕ) (hm : ∀ i, (m i : ℝ) * h (castPoint (ray i)) = H)
    (hP : Convex ℝ P) (hR : Convex ℝ R) (hcap : graftCap h R a ⊆ P)
    (hhost : graftHost h P (h (castPoint apex)+H) ⊆ R)
    (hnc : (graftCap h R a).Nonempty) (hnh : (graftHost h P (h (castPoint apex)+H)).Nonempty)
    (hab : a < h (castPoint apex)+H) (hP₀ : IsIntegralPolytope P₀) (hsub : P ⊆ P₀)
    (hloc : graftCorner h P (h (castPoint apex)+H) =
      graftCorner h (latticeRayCone apex ray) (h (castPoint apex)+H))
    (hf : IsIntegralPolytope (graftBase h R a)) :
    ∃ B : Polynomial ℚ, ∀ k : ℕ, 0 < k →
      ((dilatedLattice k (graft h P R a (h (castPoint apex)+H))).ncard : ℚ) =
      (dilatedLattice k P).ncard + (dilatedLattice k (graftCap h R a)).ncard + B.eval (k : ℚ) := by
  obtain ⟨hc,hs⟩ := integral_cone_truncation apex ray h H hH m hm
  let Htop := h (castPoint apex)+H
  have hplane (Q : Set (J → ℝ)) :
      graftSection h Q Htop = graftCorner h Q Htop ∩ {x | h x = Htop} := by
    ext x
    exact ⟨fun ⟨hx,he⟩ => ⟨⟨hx,he.le⟩,he⟩,fun ⟨⟨hx,_⟩,he⟩ => ⟨hx,he⟩⟩
  have hS : graftSection h P Htop = graftSection h (latticeRayCone apex ray) Htop := by
    rw [hplane,hplane,hloc]
  exact graft_polynomial_correction hP hR hcap hhost hnc hnh hab hP₀ hsub (hloc ▸ hc) hf (hS ▸ hs)

#print axioms integral_cone_truncation
#print axioms exists_integral_cone_truncation
#print axioms graft_polynomial_correction_of_cone
end IntegralTruncation

end KiwiLean.Wave3_7
