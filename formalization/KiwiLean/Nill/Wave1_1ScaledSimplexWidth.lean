import KiwiLean.Nill.Wave1_1SimplexCountRegion

open Set
open scoped Pointwise
namespace KiwiLean.Wave1_1

def PiIntegralWidthAtLeast {d : ℕ} (P : Set (Fin d → ℝ)) (w : ℝ) : Prop :=
  ∀ l : (Fin d → ℝ) →ₗ[ℝ] ℝ, l ≠ 0 →
    (∀ z : Fin d → ℤ, ∃ a : ℤ, l (fun i => (z i:ℝ)) = a) →
    ∃ x ∈ P, ∃ y ∈ P, w ≤ l x-l y

theorem scaled_simplex_width_exact {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    let P := convexHull ℝ (range (scaledSimplexVertex (d := d) (m:ℝ)))
    PiIntegralWidthAtLeast P m ∧ ∀ w, PiIntegralWidthAtLeast P w → w ≤ m := by
  classical
  let v := scaledSimplexVertex (d := d) (m:ℝ)
  let P := convexHull ℝ (range v)
  let B := Pi.basisFun ℝ (Fin d)
  have hz : v none = 0 := scaledSimplexVertex_zero _
  have hb (i : Fin d) : v (some i) = (m:ℝ) • B i := by
    funext j
    simp [v,scaledSimplexVertex,B,Pi.basisFun_apply,Pi.single_apply,eq_comm]
  have hp (i : Option (Fin d)) : v i ∈ P := subset_convexHull ℝ _ ⟨i,rfl⟩
  refine ⟨?_,?_⟩
  · intro l hl hZ
    have he : ∃ i, l (B i) ≠ 0 := by
      by_contra! h
      have H : l = 0 := by apply B.ext; intro i; simpa using h i
      exact hl H
    obtain ⟨i,hi⟩ := he
    let z : Fin d → ℤ := fun j => if i=j then 1 else 0
    obtain ⟨a,ha⟩ := hZ z
    have he : (fun j => (z j:ℝ)) = B i := by ext j; simp [z,B,Pi.basisFun_apply,Pi.single_apply,eq_comm]
    rw [he] at ha
    have h (i : Fin d) : l (v (some i)) = (m:ℝ)*l (B i) := by rw [hb,map_smul,smul_eq_mul]
    have haz : a ≠ 0 := by rintro rfl; exact hi (ha.trans Int.cast_zero)
    rcases lt_or_gt_of_ne haz with hn | hn
    · have H : (a:ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
      refine ⟨v none,hp none,v (some i),hp _,?_⟩
      rw [hz,map_zero,h,ha]
      nlinarith [show 0 ≤ (m:ℝ) by positivity]
    · have H : (1:ℝ) ≤ a := by exact_mod_cast hn
      refine ⟨v (some i),hp _,v none,hp none,?_⟩
      rw [hz,map_zero,h,ha]
      nlinarith [show 0 ≤ (m:ℝ) by positivity]
  · intro w hw
    let i : Fin d := ⟨0,hd⟩
    let l := LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i
    have hne : l ≠ 0 := by
      intro h
      have H : l (fun _ => 1) = 0 := DFunLike.congr_fun h _
      exact one_ne_zero H
    obtain ⟨x,hx,y,hy,hxy⟩ := hw l hne (fun z => ⟨z i,rfl⟩)
    have inP (z : Fin d → ℝ) (hz : z ∈ P) : (∀ j, 0 ≤ z j) ∧ ∑ j, z j ≤ m := by
      have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
      have he : simplexFace (scaledSimplexBasis (d := d) hmR.ne') Finset.univ = P := by
        simp [simplexFace,P,v,image_univ]; rfl
      have h := (scaled_simplexFace_region (n := 1) hmR Finset.univ Finset.univ_nonempty z)
      rw [he,Nat.cast_one,one_smul,one_mul] at h
      exact ⟨(h.mp hz).1,(h.mp hz).2.2.1⟩
    have hlx : x i ≤ m := (Finset.single_le_sum (f := x) (fun j _ => (inP x hx).1 j)
      (Finset.mem_univ i)).trans (inP x hx).2
    have hly := (inP y hy).1 i
    change w ≤ x i - y i at hxy
    linarith

#print axioms scaled_simplex_width_exact
end KiwiLean.Wave1_1
