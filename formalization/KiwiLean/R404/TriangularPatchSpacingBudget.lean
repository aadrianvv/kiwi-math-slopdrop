import KiwiLean.R404.TriangularPatchConditioning
import Mathlib.Data.Int.Interval

/-! R404 §8, (17): bounded overlap of a local test with one
longitudinal family of skeleton requirements. The bound is
independent of how many reservoirs the strip contains. -/

noncomputable section

open Set Finset
open scoped Classical

namespace KiwiLean.R404.Triangular

/-- The dropped requirements are precisely those sharing a site
with the local test. -/
theorem dropped_requirements_eq_touching {ι : Type*} (A : ι → SupportedColorTest)
    (F : Finset ι) (P : Finset Site) :
    F \ SupportedColorTest.retainNonoverlap A F P =
      F.filter fun i => ¬ Disjoint (A i).sites P := by
  ext i
  simp only [Finset.mem_sdiff,SupportedColorTest.retainNonoverlap,Finset.mem_filter]
  tauto

/-- At spacing t, requirements supported within u·t of their center
can meet a test supported within v·t at no more than 2(u+v)+1 indices. -/
theorem dropped_requirements_card_of_spacing (A : ℤ → SupportedColorTest)
    (F : Finset ℤ) (P : Finset Site) {t : ℕ} (ht : 0 < t) (u v : ℕ) (z : ℤ)
    (req : ∀ i ∈ F, ∀ w ∈ (A i).sites,
      -(u:ℤ)*(t:ℤ) ≤ w.1-i*(t:ℤ) ∧ w.1-i*(t:ℤ) ≤ (u:ℤ)*(t:ℤ))
    (hLocal : ∀ w ∈ P, -(v:ℤ)*(t:ℤ) ≤ w.1-z ∧ w.1-z ≤ (v:ℤ)*(t:ℤ)) :
    (F \ SupportedColorTest.retainNonoverlap A F P).card ≤ 2*(u+v)+1 := by
  let q := z/(t:ℤ)
  let a := (u:ℤ)+(v:ℤ)
  have ht' : 0 < (t:ℤ) := by exact_mod_cast ht
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hdiv : q*(t:ℤ) ≤ z ∧ z < (q+1)*(t:ℤ) := by
    have H := Int.mul_ediv_add_emod z (t:ℤ)
    change (t:ℤ)*q+z%(t:ℤ) = z at H
    constructor
    · nlinarith only [H,Int.emod_nonneg z ht'.ne']
    · nlinarith only [H,Int.emod_lt_of_pos z ht']
  have hIncl : F \ SupportedColorTest.retainNonoverlap A F P ⊆ Finset.Icc (q-a) (q+a) := by
    intro i hi
    obtain ⟨hiF,hiN⟩ := Finset.mem_sdiff.mp hi
    have hiD : ¬ Disjoint (A i).sites P := by
      intro hd
      exact hiN (Finset.mem_filter.mpr ⟨hiF,hd⟩)
    obtain ⟨w,hw,hP⟩ := Finset.not_disjoint_iff.mp hiD
    obtain ⟨h₁,h₂⟩ := req i hiF w hw
    obtain ⟨h₃,h₄⟩ := hLocal w hP
    apply Finset.mem_Icc.mpr
    constructor
    · apply (mul_le_mul_iff_right₀ ht').mp
      dsimp only [a]
      nlinarith only [hdiv.1,h₂,h₃]
    · have hlt : i < q+a+1 := by
        apply (mul_lt_mul_iff_right₀ ht').mp
        dsimp only [a]
        nlinarith only [hdiv.2,h₁,h₄]
      omega
  have H := Finset.card_le_card hIncl
  have hcard : ((Finset.Icc (q-a) (q+a)).card:ℤ) = (2:ℤ)*((u:ℤ)+(v:ℤ))+1 := by
    calc
      _ = q+a+1-(q-a) := Int.card_Icc_of_le (a := q-a) (b := q+a) (by omega)
      _ = _ := by dsimp [a]; ring
  exact_mod_cast ((Nat.cast_le (α := ℤ)).mpr H).trans_eq hcard

#print axioms dropped_requirements_card_of_spacing

end KiwiLean.R404.Triangular

