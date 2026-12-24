import KiwiLean.Wave3_7LocalPlacement
import KiwiLean.Wave3_7Cut

/-! A rational strict cut in smooth-corner coordinates. The host need only agree
with the standard orthant at and below the cut plane. The boundary stays in the
retained convex polytope, so the exact removed count is the strict simplex. -/
namespace KiwiLean.Wave3_7
open Finset Set
noncomputable section

def cutHeightOn (J : Type*) [Fintype J] (p : ℕ) : (J → ℝ) →ₗ[ℝ] ℝ :=
  (p:ℝ) • ∑ j : J, LinearMap.proj j

@[simp] theorem cutHeightOn_eval (J : Type*) [Fintype J] (p : ℕ) (x : J → ℝ) :
    cutHeightOn J p x = (p:ℝ)*∑ j, x j := by simp [cutHeightOn,LinearMap.sum_apply]

variable (J : Type*) [Fintype J]

def cutVertex [DecidableEq J] (p M : ℕ) (t j : J) : ℚ :=
  if t=j then (M:ℚ)/p else 0

theorem cutSection_hull [DecidableEq J] (p M : ℕ) (hp : 0<p) (hM : 0<M) :
    graftSection (cutHeightOn J p) (closedOrthant J) M =
      convexHull ℝ (Set.range fun t => rationalPoint (cutVertex J p M t)) := by
  let V := cutVertex J p M
  let A : ℝ := (M:ℝ)/p
  have pp : (0:ℝ)<p := by exact_mod_cast hp
  have mp : (0:ℝ)<M := by exact_mod_cast hM
  have ap : 0<A := div_pos mp pp
  have pa : (p:ℝ)*A=M := by dsimp [A]; field_simp
  have hv (t j : J) : rationalPoint (V t) j = if t=j then A else 0 := by
    by_cases h : t=j <;> simp [rationalPoint,V,cutVertex,h,A]
  have eq : graftSection (cutHeightOn J p) (closedOrthant J) M =
      convexHull ℝ (Set.range fun t => rationalPoint (V t)) := by
    apply Set.Subset.antisymm
    · rintro x ⟨hx,hh⟩
      change cutHeightOn J p x=(M:ℝ) at hh
      rw [cutHeightOn_eval,← pa] at hh
      have hs : ∑ j, x j=A := mul_left_cancel₀ pp.ne' hh
      have h := (convex_convexHull ℝ _).sum_mem
        (fun j (_ : j∈(univ : Finset (J))) => div_nonneg (hx j) ap.le)
        (by rw [← sum_div,hs,div_self ap.ne'])
        (fun j _ => subset_convexHull ℝ _ (mem_range_self (f := fun t => rationalPoint (V t)) j))
      have he : (∑ j, (x j/A) • rationalPoint (V j))=x := by
        funext l
        simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hv,mul_ite,ap.ne']
      rwa [he] at h
    · apply convexHull_min
      · rintro _ ⟨t,rfl⟩
        refine ⟨fun j => ?_,?_⟩
        · dsimp [rationalPoint,V,cutVertex]; split <;> positivity
        · change cutHeightOn J p (rationalPoint (V t)) = (M:ℝ)
          simpa [hv] using pa
      · intro x hx y hy s t hs ht hst
        refine ⟨fun j => add_nonneg (mul_nonneg hs (hx.1 j)) (mul_nonneg ht (hy.1 j)),?_⟩
        change cutHeightOn J p (s • x+t • y) = (M:ℝ)
        rw [map_add,map_smul,map_smul,hx.2,hy.2,smul_eq_mul,smul_eq_mul,← add_mul,hst,one_mul]
  exact eq

private theorem cut_section_rational (p M : ℕ) (hp : 0<p) (hM : 0<M) :
    IsRationalPolytope (graftSection (cutHeightOn J p) (closedOrthant J) M) := by
  classical
  rw [cutSection_hull J p M hp hM]
  exact isRationalPolytope_of_vertex_range _

private def removed (p M : ℕ) := closedOrthant J ∩ {x | cutHeightOn J p x < M}

private theorem strict_dilated_count (p M k : ℕ) (hk : 0<k) :
    (dilatedLattice k (removed J p M)).ncard = Nat.card (StrictCut (Fintype.card J) p (M*k)) := by
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  let eJ := Fintype.equivFin J
  have member (z : J → ℤ) : z ∈ dilatedLattice k (removed J p M) ↔
      (∀ j, 0≤z j) ∧ (p:ℤ)*(∑ j, z j) < (M*k:ℕ) := by
    change ((∀ j, 0≤(k:ℝ)⁻¹*(z j:ℝ)) ∧ cutHeightOn J p ((k:ℝ)⁻¹ • (fun j => (z j:ℝ))) < (M:ℝ)) ↔ _
    rw [map_smul,smul_eq_mul,cutHeightOn_eval,← div_eq_inv_mul,div_lt_iff₀ kp]
    simp only [mul_nonneg_iff_of_pos_left (inv_pos.mpr kp)]
    apply and_congr
    · exact forall_congr' (fun j => by exact_mod_cast (Iff.rfl : 0≤z j ↔ _))
    · push_cast
      exact_mod_cast (Iff.rfl : (p:ℤ)*(∑ j, z j) < (M:ℤ)*k ↔ _)
  let e : {x : J → ℕ // p*(∑ j, x j)<M*k} ≃ dilatedLattice k (removed J p M) := {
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
  let re : {x : J → ℕ // p*(∑ j, x j)<M*k} ≃ StrictCut (Fintype.card J) p (M*k) := {
    toFun x := ⟨fun j => x.val (eJ.symm j), by rw [eJ.symm.sum_comp]; exact x.property⟩
    invFun x := ⟨fun j => x.val (eJ j),by rw [eJ.sum_comp]; exact x.property⟩
    left_inv x := by ext j; simp
    right_inv x := by ext j; simp }
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (e.symm.trans re)

/-- At every positive dilation k this cut removes exactly the points counted in
`balanced_cut_count`, including all decisions about the rational boundary. -/
theorem fitted_cut_count_on (p M : ℕ) (hp : 0<p) (hM : 0<M) (P : Set (J → ℝ))
    (hP : IsRationalPolytope P) (hconv : Convex ℝ P) (P₀ : Set (J → ℝ))
    (h₀ : IsIntegralPolytope P₀) (hsub : P⊆P₀)
    (hloc : graftCorner (cutHeightOn J p) P M = graftCorner (cutHeightOn J p) (closedOrthant J) M) :
    let K := graftHost (cutHeightOn J p) P M
    IsRationalPolytope K ∧ Convex ℝ K ∧ ∀ k : ℕ, 0<k →
      (dilatedLattice k K).ncard + Nat.card (StrictCut (Fintype.card J) p (M*k)) = (dilatedLattice k P).ncard := by
  let h := cutHeightOn J p
  let K := graftHost h P M
  have sec (X : Set (J → ℝ)) : graftSection h X M = graftCorner h X M ∩ {x | h x=M} := by
    ext x; exact ⟨fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have he : graftSection h P M = graftSection h (closedOrthant J) M := by rw [sec,hloc,← sec]
  refine ⟨graft_host_rational h M hP (he ▸ cut_section_rational J p M hp hM),
    hconv.inter (convex_halfSpace_ge h.isLinear _),?_⟩
  have union_eq : K ∪ removed J p M = P := by
    ext x; constructor
    · rintro (hu|hl)
      · exact hu.1
      · have hb : x∈graftCorner h (closedOrthant J) M := ⟨hl.1,(show h x<M from hl.2).le⟩
        exact (hloc.symm ▸ hb : x∈graftCorner h P M).1
    · intro hx
      by_cases hg : M≤h x
      · exact Or.inl ⟨hx,hg⟩
      · have hb : x∈graftCorner h P M := ⟨hx,(lt_of_not_ge hg).le⟩
        exact Or.inr ⟨(hloc ▸ hb : x∈graftCorner h (closedOrthant J) M).1,lt_of_not_ge hg⟩
  intro k hk
  have union_d : dilatedLattice k K ∪ dilatedLattice k (removed J p M) = dilatedLattice k P :=
    congrArg (dilatedLattice k) union_eq
  have hd : Disjoint (dilatedLattice k K) (dilatedLattice k (removed J p M)) :=
    disjoint_left.mpr (fun z h₁ h₂ =>
      (not_lt_of_ge (show (M:ℝ) ≤ h _ from h₁.2)) (show h _ < (M:ℝ) from h₂.2))
  obtain ⟨_,hfin⟩ := h₀.count
  have hf : (dilatedLattice k P).Finite := (hfin k hk).1.subset (preimage_mono hsub)
  rw [← strict_dilated_count J p M k hk,← union_d]
  rw [← union_d] at hf
  exact (Set.ncard_union_eq hd (hf.subset subset_union_left) (hf.subset subset_union_right)).symm

abbrev cutHeight (d p : ℕ) := cutHeightOn (Fin d) p

theorem fitted_cut_count (d p M : ℕ) (hp : 0<p) (hM : 0<M) (P : Set (Fin d → ℝ))
    (hP : IsRationalPolytope P) (hconv : Convex ℝ P) (P₀ : Set (Fin d → ℝ))
    (h₀ : IsIntegralPolytope P₀) (hsub : P⊆P₀)
    (hloc : graftCorner (cutHeight d p) P M = graftCorner (cutHeight d p) (closedOrthant (Fin d)) M) :
    let K := graftHost (cutHeight d p) P M
    IsRationalPolytope K ∧ Convex ℝ K ∧ ∀ k : ℕ, 0<k →
      (dilatedLattice k K).ncard + Nat.card (StrictCut d p (M*k)) = (dilatedLattice k P).ncard := by
  simpa only [Fintype.card_fin] using fitted_cut_count_on (Fin d) p M hp hM P hP hconv P₀ h₀ hsub hloc

#print axioms fitted_cut_count_on
#print axioms fitted_cut_count
end
end KiwiLean.Wave3_7
