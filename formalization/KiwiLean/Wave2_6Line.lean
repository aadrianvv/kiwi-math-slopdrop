module
public import KiwiLean.Wave2_6MinimalFamily
public import KiwiLean.Wave2_6Split
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

@[expose] public section
namespace KiwiLean.Wave2_6
open Finset Set

theorem line_helly_upper {k : ℕ} : IsHellyBound (fun z : ℤ => (z:ℝ)) k 2 := by
  classical
  intro ι _ A hA hfull
  obtain ⟨X,S,w,hk,heq,_,hpriv⟩ := exists_minimal_lattice_family
    (fun z : ℤ => (z:ℝ)) A hfull
  refine ⟨S,?_,by rw [heq,Set.encard_coe_eq_coe_finsetCard,hk]⟩
  by_cases hS : S.Nonempty
  · have hU : (univ : Finset S).Nonempty := by
      obtain ⟨i,hi⟩ := hS
      exact ⟨⟨i,hi⟩,mem_univ _⟩
    obtain ⟨l,_,hl⟩ := exists_min_image (univ : Finset S) w hU
    obtain ⟨r,_,hr⟩ := exists_max_image (univ : Finset S) w hU
    have hsub : S ⊆ {l.val,r.val} := by
      intro i hi
      let v : S := ⟨i,hi⟩
      by_contra hn
      have hl' : l.val ≠ i := fun e => hn (by simp [← e])
      have hr' : r.val ≠ i := fun e => hn (by simp [← e])
      have H : ((w l:ℤ):ℝ) ∈ A i := (hpriv l).2 i hi hl'.symm
      have H' : ((w r:ℤ):ℝ) ∈ A i := (hpriv r).2 i hi hr'.symm
      have Hmid : ((w v:ℤ):ℝ) ∈ Set.Icc ((w l:ℤ):ℝ) ((w r:ℤ):ℝ) :=
        ⟨by exact_mod_cast hl v (mem_univ _), by exact_mod_cast hr v (mem_univ _)⟩
      exact (hpriv v).1 ((hA i).ordConnected.out H H' Hmid)
    exact (Finset.card_le_card hsub).trans (by by_cases h : l.val = r.val <;> simp [h])
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

theorem line_helly_lower {t : ℕ} (ht : IsHellyBound (fun z : ℤ => (z:ℝ)) 5 t) : 2 ≤ t := by
  classical
  let V : Finset ℤ := {0,6}
  let X : Finset ℤ := {1,2,3,4,5}
  have hl (z : ℤ) : (z:ℝ) ∈ Set.Icc (0:ℝ) 6 ↔ z ∈ V ∨ z ∈ X := by
    simp [V,X,Set.mem_Icc]
    norm_cast
    omega
  have he (v : ℤ) (hv : v ∈ V) :
      (v:ℝ) ∈ (Set.Icc (0:ℝ) 6).extremePoints ℝ := by
    rw [Set.extremePoints_Icc (by norm_num)]
    simp [V] at hv
    rcases hv with rfl | rfl <;> simp
  have H := card_le_hellyBound (f := fun z : ℤ => (z:ℝ))
    Int.cast_injective (convex_Icc (0:ℝ) 6) V X (by simp [V]) (by decide : Disjoint V X)
    he hl (show IsHellyBound (fun z : ℤ => (z:ℝ)) X.card t from (by decide : X.card = 5).symm ▸ ht)
  simpa [V] using H

theorem line_helly_five : IsLeast {t : ℕ | IsHellyBound (fun z : ℤ => (z:ℝ)) 5 t} 2 :=
  ⟨line_helly_upper, fun _ h => line_helly_lower h⟩

#print axioms line_helly_five

theorem line_helly_equiv {t : ℕ} :
    IsHellyBound (@standardLattice 1) 5 t ↔ IsHellyBound (fun z : ℤ => (z:ℝ)) 5 t := by
  let e := Equiv.funUnique (Fin 1) ℤ
  let L := LinearEquiv.funUnique (Fin 1) ℝ ℝ
  on_goal 1 => constructor
  · intro h ι _ A hA hcard
    let B (i : ι) := L ⁻¹' A i
    have hc (i) : Convex ℝ (B i) := (hA i).linear_preimage L.toLinearMap
    have ec (S : Finset ι) : {z | ∀ i ∈ S, standardLattice z ∈ B i}.encard =
        {z : ℤ | ∀ i ∈ S, (z:ℝ) ∈ A i}.encard := by
      convert Set.encard_preimage_of_bijective e.bijective {z : ℤ | ∀ i ∈ S, (z:ℝ) ∈ A i} using 1
      congr 1
    obtain ⟨S,hS,hk⟩ := h ι B hc (by have H := ec Finset.univ; simp only [Finset.mem_univ,true_implies] at H; rw [H]; exact hcard)
    exact ⟨S,hS,(ec S).symm.trans hk⟩
  · intro h ι _ A hA hcard
    let B (i : ι) := L.symm ⁻¹' A i
    have hc (i) : Convex ℝ (B i) := (hA i).linear_preimage L.symm.toLinearMap
    have ec (S : Finset ι) : {z : ℤ | ∀ i ∈ S, (z:ℝ) ∈ B i}.encard =
        {z | ∀ i ∈ S, standardLattice z ∈ A i}.encard := by
      convert Set.encard_preimage_of_bijective e.symm.bijective
        {z | ∀ i ∈ S, standardLattice z ∈ A i} using 1
      congr 1
    obtain ⟨S,hS,hk⟩ := h ι B hc (by have H := ec Finset.univ; simp only [Finset.mem_univ,true_implies] at H; rw [H]; exact hcard)
    exact ⟨S,hS,(ec S).symm.trans hk⟩

theorem standard_helly_five_one : IsLeast {t : ℕ | IsHellyBound (@standardLattice 1) 5 t} 2 :=
  ⟨line_helly_equiv.mpr line_helly_upper, fun _ h => line_helly_lower (line_helly_equiv.mp h)⟩

#print axioms standard_helly_five_one
end KiwiLean.Wave2_6
