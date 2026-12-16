import KiwiLean.R404.TriangularConditionalPatchBudget
import KiwiLean.R404.TriangularPatchSpacingBudget

/-! R404 §8, (17): several longitudinal families and the union of the
two actual local tests have bounded overlap, independently of k. -/

noncomputable section

open Set Finset
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

private theorem index_near_of_common_coordinate {t u v : ℕ} (ht : 0 < t)
    {z i w : ℤ}
    (hi : -(u:ℤ)*(t:ℤ) ≤ w-i*(t:ℤ) ∧ w-i*(t:ℤ) ≤ (u:ℤ)*(t:ℤ))
    (hw : -(v:ℤ)*(t:ℤ) ≤ w-z ∧ w-z ≤ (v:ℤ)*(t:ℤ)) :
    i ∈ Finset.Icc (z/(t:ℤ)-((u:ℤ)+(v:ℤ))) (z/(t:ℤ)+((u:ℤ)+(v:ℤ))) := by
  let q := z/(t:ℤ)
  let a := (u:ℤ)+(v:ℤ)
  have ht' : 0 < (t:ℤ) := by exact_mod_cast ht
  have H := Int.mul_ediv_add_emod z (t:ℤ)
  change (t:ℤ)*q+z%(t:ℤ) = z at H
  have hdiv : q*(t:ℤ) ≤ z ∧ z < (q+1)*(t:ℤ) := by
    exact ⟨by nlinarith only [H,Int.emod_nonneg z ht'.ne'],
      by nlinarith only [H,Int.emod_lt_of_pos z ht']⟩
  apply Finset.mem_Icc.mpr
  constructor
  · apply (mul_le_mul_iff_right₀ ht').mp
    change (t:ℤ)*(q-((u:ℤ)+(v:ℤ))) ≤ (t:ℤ)*i
    nlinarith only [hdiv.1,hi.2,hw.1]
  · have hlt : i < q+a+1 := by
      apply (mul_lt_mul_iff_right₀ ht').mp
      dsimp only [a]
      nlinarith only [hdiv.2,hi.1,hw.2]
    omega

/-- Each support is labelled by a finite family and an injective
longitudinal grid index within its family. Hence the number of dropped
requirements is bounded by the family count times the strip length. -/
theorem dropped_requirements_card_of_family_spacing {ι : Type*} {f t : ℕ}
    (e : ι ↪ Fin f × ℤ) (A : ι → SupportedColorTest) (F : Finset ι) (P : Finset Site)
    (ht : 0 < t) (u v : ℕ) (z : ℤ)
    (req : ∀ i ∈ F, ∀ w ∈ (A i).sites,
      -(u:ℤ)*(t:ℤ) ≤ w.1-(e i).2*(t:ℤ) ∧ w.1-(e i).2*(t:ℤ) ≤ (u:ℤ)*(t:ℤ))
    (localBound : ∀ w ∈ P, -(v:ℤ)*(t:ℤ) ≤ w.1-z ∧ w.1-z ≤ (v:ℤ)*(t:ℤ)) :
    (F \ SupportedColorTest.retainNonoverlap A F P).card ≤ f*(2*(u+v)+1) := by
  let q := z/(t:ℤ)
  let a := (u:ℤ)+(v:ℤ)
  let I := Finset.Icc (q-a) (q+a)
  have hI : ((I.card:ℕ):ℤ) = (2:ℤ)*((u:ℤ)+(v:ℤ))+1 := by
    dsimp [I]
    calc
      _ = q+a+1-(q-a) := Int.card_Icc_of_le (a := q-a) (b := q+a) (by omega)
      _ = _ := by dsimp [a]; ring
  have hC : I.card = 2*(u+v)+1 := by exact_mod_cast hI
  have hIncl : (F \ SupportedColorTest.retainNonoverlap A F P).map e ⊆
      (Finset.univ : Finset (Fin f)) ×ˢ I := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨hiF,hiN⟩ := Finset.mem_sdiff.mp hi
    have HD : ¬ Disjoint (A i).sites P := fun H => hiN (Finset.mem_filter.mpr ⟨hiF,H⟩)
    obtain ⟨w,hw,hP⟩ := Finset.not_disjoint_iff.mp HD
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      index_near_of_common_coordinate ht (req i hiF w hw) (localBound w hP)⟩
  have H := Finset.card_le_card hIncl
  simpa only [Finset.card_map,Finset.card_product,Finset.card_univ,Fintype.card_fin,hC] using H

/-- Approximating a remote patch requires both the local counts and
an independent zero arm; a requirement that meets their union meets
at least one of the two test sets. -/
theorem dropped_requirements_card_union {ι : Type*}
    (A : ι → SupportedColorTest) (F : Finset ι) (P Q : Finset Site) :
    (F \ SupportedColorTest.retainNonoverlap A F (P∪Q)).card ≤
      (F \ SupportedColorTest.retainNonoverlap A F P).card +
      (F \ SupportedColorTest.retainNonoverlap A F Q).card := by
  apply (Finset.card_le_card ?_).trans (Finset.card_union_le
    (F \ SupportedColorTest.retainNonoverlap A F P) (F \ SupportedColorTest.retainNonoverlap A F Q))
  intro i hi
  obtain ⟨hiF,hiN⟩ := Finset.mem_sdiff.mp hi
  have HD : ¬ Disjoint (A i).sites (P∪Q) := fun H => hiN (Finset.mem_filter.mpr ⟨hiF,H⟩)
  obtain ⟨z,hz,hPQ⟩ := Finset.not_disjoint_iff.mp HD
  exact Finset.mem_union.mpr ((Finset.mem_union.mp hPQ).imp
    (fun h => Finset.mem_sdiff.mpr ⟨hiF,fun hn => Finset.disjoint_left.mp (Finset.mem_filter.mp hn).2 hz h⟩)
    (fun h => Finset.mem_sdiff.mpr ⟨hiF,fun hn => Finset.disjoint_left.mp (Finset.mem_filter.mp hn).2 hz h⟩))

private theorem first_coord_bound_of_box {z w : Site} {r l : ℕ}
    (hw : w ∈ boxAround z r) (hr : r ≤ l) :
    -(l:ℤ) ≤ w.1-z.1 ∧ w.1-z.1 ≤ (l:ℤ) := by
  have hd : (w.1-z.1).natAbs ≤ r := by
    have H : max (w.1-z.1).natAbs (w.2-z.2).natAbs ≤ r := hw
    exact le_trans (le_max_left ..) H
  apply abs_le.mp
  rw [← Int.natCast_natAbs]
  exact_mod_cast hd.trans hr

namespace PatchSkeleton

variable {ι κ : Type*} (D : PatchSkeleton ι κ)

/-- Both actual local test supports have a uniform drop bound. A
remote test is the disjoint-geometry zero-arm block plus its own
patch block; we count overlap with both without treating their union
as one contiguous interval. -/
theorem local_patch_drop_bounds_of_family_placement {f g l : ℕ} (hl : 0 < l)
    (F : Finset ι) (G : Finset κ) (eF : ι ↪ Fin f × ℤ) (eG : κ ↪ Fin g × ℤ) (u : ℕ)
    (ho : ∀ i ∈ F, ∀ w ∈ (D.opened i).sites,
      -(u:ℤ)*(l:ℤ) ≤ w.1-(eF i).2*(l:ℤ) ∧ w.1-(eF i).2*(l:ℤ) ≤ (u:ℤ)*(l:ℤ))
    (hc : ∀ i ∈ G, ∀ w ∈ (D.closed i).sites,
      -(u:ℤ)*(l:ℤ) ≤ w.1-(eG i).2*(l:ℤ) ∧ w.1-(eG i).2*(l:ℤ) ≤ (u:ℤ)*(l:ℤ)) :
    let d := 2*((f+g)*(2*(u+1)+1))
    ((F \ D.retainOpen F (reservoirAnchorPatchTestSites l)).card+
      (G \ D.retainClosed G (reservoirAnchorPatchTestSites l)).card ≤ d) ∧
    ∀ j : Site, (F \ D.retainOpen F (reservoirRemotePatchTestSites l j)).card+
      (G \ D.retainClosed G (reservoirRemotePatchTestSites l j)).card ≤ d := by
  let a := f*(2*(u+1)+1)
  let c := g*(2*(u+1)+1)
  have hBox (z : Site) (r : ℕ) (hr : r ≤ l) :
      let P := (finite_boxAround z r).toFinset
      (F \ D.retainOpen F P).card ≤ a ∧ (G \ D.retainClosed G P).card ≤ c := by
    let P := (finite_boxAround z r).toFinset
    have H : ∀ w ∈ P, -(1:ℤ)*(l:ℤ) ≤ w.1-z.1 ∧ w.1-z.1 ≤ (1:ℤ)*(l:ℤ) := by
      intro w hw
      simpa only [one_mul,neg_mul] using first_coord_bound_of_box ((finite_boxAround z r).mem_toFinset.mp hw) hr
    exact ⟨dropped_requirements_card_of_family_spacing eF D.opened F P hl u 1 z.1 ho H,
      dropped_requirements_card_of_family_spacing eG D.closed G P hl u 1 z.1 hc H⟩
  have hAC : a+c = (f+g)*(2*(u+1)+1) := by dsimp [a,c]; ring
  constructor
  · obtain ⟨h₁,h₂⟩ := hBox 0 (2*(l/10)) (by omega)
    exact (Nat.add_le_add h₁ h₂).trans (by omega)
  · intro j
    let P := (finite_boxAround 0 (l/1000)).toFinset
    let Q := (finite_boxAround (patchCenter (reservoirPatchStep l) j) (2*reservoirPatchStep l)).toFinset
    obtain ⟨h₁,h₂⟩ := hBox 0 (l/1000) (Nat.div_le_self _ _)
    obtain ⟨h₃,h₄⟩ := hBox (patchCenter (reservoirPatchStep l) j)
      (2*reservoirPatchStep l) (by unfold reservoirPatchStep; omega)
    have H₁ := dropped_requirements_card_union D.opened F P Q
    have H₂ := dropped_requirements_card_union D.closed G P Q
    change (F \ SupportedColorTest.retainNonoverlap D.opened F (P∪Q)).card +
      (G \ SupportedColorTest.retainNonoverlap D.closed G (P∪Q)).card ≤ _
    exact (Nat.add_le_add H₁ H₂).trans
      ((Nat.add_le_add (Nat.add_le_add h₁ h₃) (Nat.add_le_add h₂ h₄)).trans (by omega))

end PatchSkeleton

#print axioms PatchSkeleton.local_patch_drop_bounds_of_family_placement

end KiwiLean.R404.Triangular

