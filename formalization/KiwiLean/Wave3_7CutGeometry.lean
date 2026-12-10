import KiwiLean.Wave3_7RationalGraft
import KiwiLean.Wave3_7Cut

/-! A rational strict cut in smooth-corner coordinates. The host need only agree
with the standard orthant at and below the cut plane. The boundary stays in the
retained convex polytope, so the exact removed count is the strict simplex. -/
namespace KiwiLean.Wave3_7
open Finset Set
noncomputable section

def cutHeight (d p : ℕ) : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  (p:ℝ) • ∑ j : Fin d, LinearMap.proj j

@[simp] private theorem cutHeight_eval (d p : ℕ) (x : Fin d → ℝ) :
    cutHeight d p x = (p:ℝ)*∑ j, x j := by simp [cutHeight,LinearMap.sum_apply]

private def orthant (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ j, 0≤x j}

private theorem cut_section_rational (d p M : ℕ) (hp : 0<p) (hM : 0<M) :
    IsRationalPolytope (graftSection (cutHeight d p) (orthant d) M) := by
  let V (t j : Fin d) : ℚ := if t=j then (M:ℚ)/p else 0
  let A : ℝ := (M:ℝ)/p
  have pp : (0:ℝ)<p := by exact_mod_cast hp
  have mp : (0:ℝ)<M := by exact_mod_cast hM
  have ap : 0<A := div_pos mp pp
  have pa : (p:ℝ)*A=M := by dsimp [A]; field_simp
  have hv (t j : Fin d) : rationalPoint (V t) j = if t=j then A else 0 := by
    by_cases h : t=j <;> simp [rationalPoint,V,h,A]
  have eq : graftSection (cutHeight d p) (orthant d) M =
      convexHull ℝ (Set.range fun t => rationalPoint (V t)) := by
    apply Set.Subset.antisymm
    · rintro x ⟨hx,hh⟩
      change cutHeight d p x=(M:ℝ) at hh
      rw [cutHeight_eval,← pa] at hh
      have hs : ∑ j, x j=A := mul_left_cancel₀ pp.ne' hh
      have h := (convex_convexHull ℝ _).sum_mem
        (fun j (_ : j∈(univ : Finset (Fin d))) => div_nonneg (hx j) ap.le)
        (by rw [← sum_div,hs,div_self ap.ne'])
        (fun j _ => subset_convexHull ℝ _ (mem_range_self (f := fun t => rationalPoint (V t)) j))
      have he : (∑ j, (x j/A) • rationalPoint (V j))=x := by
        funext l
        simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hv,mul_ite,ap.ne']
      rwa [he] at h
    · apply convexHull_min
      · rintro _ ⟨t,rfl⟩
        refine ⟨fun j => ?_,?_⟩
        · dsimp [rationalPoint,V]; split <;> positivity
        · change cutHeight d p (rationalPoint (V t)) = (M:ℝ)
          simpa [hv] using pa
      · intro x hx y hy s t hs ht hst
        refine ⟨fun j => add_nonneg (mul_nonneg hs (hx.1 j)) (mul_nonneg ht (hy.1 j)),?_⟩
        change cutHeight d p (s • x+t • y) = (M:ℝ)
        rw [map_add,map_smul,map_smul,hx.2,hy.2,smul_eq_mul,smul_eq_mul,← add_mul,hst,one_mul]
  rw [eq]; exact isRationalPolytope_of_vertex_range V

private def removed (d p M : ℕ) := orthant d ∩ {x | cutHeight d p x < M}

private theorem strict_dilated_count (d p M k : ℕ) (hk : 0<k) :
    (dilatedLattice k (removed d p M)).ncard = Nat.card (StrictCut d p (M*k)) := by
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have member (z : Fin d → ℤ) : z ∈ dilatedLattice k (removed d p M) ↔
      (∀ j, 0≤z j) ∧ (p:ℤ)*(∑ j, z j) < (M*k:ℕ) := by
    change ((∀ j, 0≤(k:ℝ)⁻¹*(z j:ℝ)) ∧ cutHeight d p ((k:ℝ)⁻¹ • (fun j => (z j:ℝ))) < (M:ℝ)) ↔ _
    rw [map_smul,smul_eq_mul,cutHeight_eval,← div_eq_inv_mul,div_lt_iff₀ kp]
    simp only [mul_nonneg_iff_of_pos_left (inv_pos.mpr kp)]
    apply and_congr
    · exact forall_congr' (fun j => by exact_mod_cast (Iff.rfl : 0≤z j ↔ _))
    · push_cast
      exact_mod_cast (Iff.rfl : (p:ℤ)*(∑ j, z j) < (M:ℤ)*k ↔ _)
  let e : StrictCut d p (M*k) ≃ dilatedLattice k (removed d p M) := {
    toFun := fun x => ⟨fun j => (x.val j:ℤ),(member _).mpr ⟨fun j => Int.natCast_nonneg _,by
      exact_mod_cast x.property⟩⟩
    invFun := fun z => ⟨fun j => (z.val j).toNat,by
      obtain ⟨hn,hs⟩ := (member z.val).mp z.property
      have he (j) : (((z.val j).toNat:ℕ):ℤ)=z.val j := Int.toNat_of_nonneg (hn j)
      exact_mod_cast (show (p:ℤ)*(∑ j, (((z.val j).toNat:ℕ):ℤ)) < (M*k:ℕ) by simpa only [he] using hs)⟩
    left_inv := fun _ => rfl
    right_inv := fun z => by
      apply Subtype.ext; funext j
      exact Int.toNat_of_nonneg (((member z.val).mp z.property).1 j) }
  rw [← Nat.card_coe_set_eq]; exact Nat.card_congr e.symm

/-- At every positive dilation k this cut removes exactly the points counted in
`balanced_cut_count`, including all decisions about the rational boundary. -/
theorem fitted_cut_count (d p M : ℕ) (hp : 0<p) (hM : 0<M) (P : Set (Fin d → ℝ))
    (hP : IsRationalPolytope P) (hconv : Convex ℝ P) (P₀ : Set (Fin d → ℝ))
    (h₀ : IsIntegralPolytope P₀) (hsub : P⊆P₀)
    (hloc : graftCorner (cutHeight d p) P M = graftCorner (cutHeight d p) (orthant d) M) :
    let K := graftHost (cutHeight d p) P M
    IsRationalPolytope K ∧ Convex ℝ K ∧ ∀ k : ℕ, 0<k →
      (dilatedLattice k K).ncard + Nat.card (StrictCut d p (M*k)) = (dilatedLattice k P).ncard := by
  let h := cutHeight d p
  let K := graftHost h P M
  have sec (X : Set (Fin d → ℝ)) : graftSection h X M = graftCorner h X M ∩ {x | h x=M} := by
    ext x; exact ⟨fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have he : graftSection h P M = graftSection h (orthant d) M := by rw [sec,hloc,← sec]
  refine ⟨graft_host_rational h M hP (he ▸ cut_section_rational d p M hp hM),
    hconv.inter (convex_halfSpace_ge h.isLinear _),?_⟩
  have union_eq : K ∪ removed d p M = P := by
    ext x; constructor
    · rintro (hu|hl)
      · exact hu.1
      · have hb : x∈graftCorner h (orthant d) M := ⟨hl.1,(show h x<M from hl.2).le⟩
        exact (hloc.symm ▸ hb : x∈graftCorner h P M).1
    · intro hx
      by_cases hg : M≤h x
      · exact Or.inl ⟨hx,hg⟩
      · have hb : x∈graftCorner h P M := ⟨hx,(lt_of_not_ge hg).le⟩
        exact Or.inr ⟨(hloc ▸ hb : x∈graftCorner h (orthant d) M).1,lt_of_not_ge hg⟩
  intro k hk
  have union_d : dilatedLattice k K ∪ dilatedLattice k (removed d p M) = dilatedLattice k P :=
    congrArg (dilatedLattice k) union_eq
  have hd : Disjoint (dilatedLattice k K) (dilatedLattice k (removed d p M)) :=
    disjoint_left.mpr (fun z h₁ h₂ =>
      (not_lt_of_ge (show (M:ℝ) ≤ h _ from h₁.2)) (show h _ < (M:ℝ) from h₂.2))
  obtain ⟨_,hfin⟩ := h₀.count
  have hf : (dilatedLattice k P).Finite := (hfin k hk).1.subset (preimage_mono hsub)
  rw [← strict_dilated_count d p M k hk,← union_d]
  rw [← union_d] at hf
  exact (Set.ncard_union_eq hd (hf.subset subset_union_left) (hf.subset subset_union_right)).symm

#print axioms fitted_cut_count
end
end KiwiLean.Wave3_7
