import KiwiLean.R404.TriangularPatchGridCover
import KiwiLean.R404.TriangularPatchBudgets

/-! R404 §8, (17): convert the literal patch cover into origin-cluster
count inequalities, including the fixed-size cover of each reservoir. -/

noncomputable section

open Set Finset MeasureTheory Function
open scoped Classical BigOperators

namespace KiwiLean.R404.Triangular

theorem patchOriginCount_eq_ncard (z : Site) (M : ℕ) (ω : Config) :
    patchOriginCount z M ω = ((originCluster ω ∩ boxAround z M).ncard:ℝ) := by
  let A : Finset (boxAround 0 M) := Finset.univ.filter fun x => z+x.val ∈ originCluster ω
  let f (x : boxAround 0 M) := z+x.val
  have hf : Injective f := fun _ _ h => Subtype.ext (add_left_cancel h)
  have he : (↑(A.image f) : Set Site) = originCluster ω ∩ boxAround z M := by
    ext y
    simp only [Finset.coe_image,Set.mem_image,Finset.mem_coe,A,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hD : latticeDist z (f x) ≤ M := by
        simpa only [f,add_zero] using ((latticeDist_add_left z 0 x.val).trans_le x.property)
      exact ⟨hx,hD⟩
    · rintro ⟨hy,hbox⟩
      have H : y-z ∈ boxAround 0 M := by
        change latticeDist 0 (y-z) ≤ M
        exact (by simp only [latticeDist,sub_zero] : latticeDist 0 (y-z) = latticeDist z y).trans_le hbox
      have hadd : z+(y-z) = y := by abel
      exact ⟨⟨y-z,H⟩,by simpa only [hadd] using hy,hadd⟩
  have hcard : (originCluster ω ∩ boxAround z M).ncard = A.card := by
    rw [← he,Set.ncard_coe_finset,Finset.card_image_of_injective A hf]
  rw [hcard]
  calc
    _ = ∑ x ∈ A, (1:ℝ) := by
      unfold patchOriginCount A
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : z+x.val ∈ originCluster ω <;> simp [h]
    _ = _ := by simp

theorem reservoirShieldRectangle_finite (k l : ℕ) : (reservoirShieldRectangle k l).Finite := by
  refine ((Set.finite_Icc (a := -(6*(l:ℤ))) (b := (8*(k:ℤ)+6)*(l:ℤ))).prod
    (Set.finite_Icc (a := -(6*(l:ℤ))) (b := 6*(l:ℤ)))).subset ?_
  rintro x ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩

private theorem finite_count_le_patches {ι : Type*} (F : Finset ι) (V : Set Site)
    {A B : Set Site} (hA : A.Finite) (hB : B.Finite) (P : ι → Set Site) (hP : ∀ i, (P i).Finite)
    (hcover : ∀ x ∈ A, x ∈ B ∨ ∃ i ∈ F, x ∈ P i) :
    ((V ∩ A).ncard:ℝ) ≤ ((V ∩ B).ncard:ℝ) + ∑ i ∈ F, ((V ∩ P i).ncard:ℝ) := by
  have HA := hA.subset (show V ∩ A ⊆ A from inter_subset_right)
  have HB := hB.subset (show V ∩ B ⊆ B from inter_subset_right)
  have HP (i : ι) := (hP i).subset (show V ∩ P i ⊆ P i from inter_subset_right)
  let X := HA.toFinset
  let Y := HB.toFinset
  let Q (i : ι) := (HP i).toFinset
  have H : X ⊆ Y ∪ F.biUnion Q := by
    intro x hx
    have Hx : x ∈ V ∩ A := HA.mem_toFinset.mp hx
    rcases hcover x Hx.2 with H | ⟨i,hi,hip⟩
    · exact Finset.mem_union.mpr (.inl (HB.mem_toFinset.mpr ⟨Hx.1,H⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨i,hi,(HP i).mem_toFinset.mpr ⟨Hx.1,hip⟩⟩))
  have hcard : X.card ≤ Y.card + ∑ i ∈ F, (Q i).card :=
    (Finset.card_le_card H).trans (Finset.card_union_le _ _ |>.trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hx : X.card = (V ∩ A).ncard := (Set.ncard_eq_toFinset_card _ _).symm
  have hy : Y.card = (V ∩ B).ncard := (Set.ncard_eq_toFinset_card _ _).symm
  have hq (i : ι) : (Q i).card = (V ∩ P i).ncard := (Set.ncard_eq_toFinset_card _ _).symm
  simp_rw [hx,hy,hq] at hcard
  exact_mod_cast hcard

theorem shield_originCount_le_anchored_and_remote_patches {k l : ℕ} (hl : 100 ≤ l) (ω : Config) :
    ((originCluster ω ∩ reservoirShieldRectangle k l).ncard:ℝ) ≤
      truncatedVolume ((l/10:ℕ):ℝ) ω +
        ∑ j ∈ remoteReservoirPatchIndices k l,
          patchOriginCount (patchCenter (reservoirPatchStep l) j) (reservoirPatchStep l) ω := by
  have H := finite_count_le_patches (remoteReservoirPatchIndices k l) (originCluster ω)
    (reservoirShieldRectangle_finite k l) (finite_boxAround 0 (l/10))
    (fun j => boxAround (patchCenter (reservoirPatchStep l) j) (reservoirPatchStep l))
    (fun j => finite_boxAround _ _) (fun x hx => by
      by_cases h : x ∈ boxAround 0 (l/10)
      · exact .inl h
      · exact .inr (remoteReservoirPatch_cover hl hx h))
  simp_rw [patchOriginCount_eq_ncard]
  simpa only [truncatedVolume,Set.ncard,latticeBox_nat_eq_boxAround] using H

def positivityReservoirCenter (l i : ℕ) : Site := (8*(i:ℤ)*(l:ℤ),0)

theorem positivityReservoirBox_in_shield {k l i : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    boxAround (positivityReservoirCenter l i) l ⊆ reservoirShieldRectangle k l := by
  intro x hx
  let w := positivityReservoirCenter l i
  have Hmax : max (x.1-w.1).natAbs (x.2-w.2).natAbs ≤ l := hx
  have H₁ : (x.1-w.1).natAbs ≤ l := (le_max_left ..).trans Hmax
  have H₂ : x.2.natAbs ≤ l := by
    have H := (le_max_right _ _).trans Hmax
    simpa only [w,positivityReservoirCenter,sub_zero] using H
  have H₁' : |x.1-w.1| ≤ (l:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast H₁
  have H₂' : |x.2| ≤ (l:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast H₂
  have hb₁ := abs_le.mp H₁'
  have hb₂ := abs_le.mp H₂'
  have Hi : (1:ℤ) ≤ (i:ℤ) := by exact_mod_cast hi
  have Hik : (i:ℤ) ≤ (k:ℤ) := by exact_mod_cast hik
  have Hl : (0:ℤ) ≤ (l:ℤ) := by positivity
  have bound : 8*(l:ℤ) ≤ w.1 ∧ w.1 ≤ 8*(k:ℤ)*(l:ℤ) := by
    dsimp [w,positivityReservoirCenter]
    constructor
    · nlinarith only [mul_nonneg (by linarith only [Hi] : 0 ≤ (i:ℤ)-1) Hl]
    · nlinarith only [mul_nonneg (by linarith only [Hik] : 0 ≤ (k:ℤ)-(i:ℤ)) Hl]
  change -(6*(l:ℤ)) ≤ x.1 ∧ x.1 ≤ (8*(k:ℤ)+6)*(l:ℤ) ∧ -(6*(l:ℤ)) ≤ x.2 ∧ x.2 ≤ 6*(l:ℤ)
  exact ⟨by linarith only [hb₁.1,bound.1,Hl],
    by nlinarith only [hb₁.2,bound.2,Hl],
    by linarith only [hb₂.1,Hl],by linarith only [hb₂.2,Hl]⟩

theorem positivityReservoirBox_outside_anchor {l i : ℕ} (hl : 0 < l) (hi : 1 ≤ i) :
    Disjoint (boxAround (positivityReservoirCenter l i) l) (boxAround 0 (l/10)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  let w := positivityReservoirCenter l i
  have hR : latticeDist 0 w = 8*i*l := by
    simp [latticeDist,siteRadius,w,positivityReservoirCenter,Int.natAbs_mul]
  have H := latticeDist_triangle 0 x w
  have H₁ : latticeDist 0 x ≤ l/10 := hy
  have H₂ : latticeDist x w ≤ l := by rw [latticeDist_comm]; exact hx
  have hIl : l ≤ i*l := by simpa only [one_mul] using Nat.mul_le_mul_right l hi
  have H' : 8*l ≤ latticeDist 0 w := by
    rw [hR,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 8 hIl
  have clash := H'.trans H
  omega

theorem reservoir_originCount_le_remote_patches {k l i : ℕ} (hl : 100 ≤ l) (hi : 1 ≤ i) (hik : i ≤ k)
    (ω : Config) :
    let w := positivityReservoirCenter l i
    ((originCluster ω ∩ boxAround w l).ncard:ℝ) ≤
      ∑ j ∈ reservoirBoxPatchIndices k l w,
        patchOriginCount (patchCenter (reservoirPatchStep l) j) (reservoirPatchStep l) ω := by
  let w := positivityReservoirCenter l i
  have H := finite_count_le_patches (reservoirBoxPatchIndices k l w) (originCluster ω)
    (finite_boxAround w l) (Set.finite_empty : (∅ : Set Site).Finite)
    (fun j => boxAround (patchCenter (reservoirPatchStep l) j) (reservoirPatchStep l))
    (fun j => finite_boxAround _ _) (fun x hx => by
      have hFar : x ∉ boxAround 0 (l/10) :=
        Set.disjoint_left.mp (positivityReservoirBox_outside_anchor (by omega) hi) hx
      exact .inr (reservoirBoxPatch_cover hl (positivityReservoirBox_in_shield hi hik hx) hFar hx))
  simp_rw [patchOriginCount_eq_ncard]
  simpa only [Set.inter_empty,Set.ncard_empty,Nat.cast_zero,zero_add] using H

#print axioms shield_originCount_le_anchored_and_remote_patches
#print axioms reservoir_originCount_le_remote_patches

end KiwiLean.R404.Triangular

