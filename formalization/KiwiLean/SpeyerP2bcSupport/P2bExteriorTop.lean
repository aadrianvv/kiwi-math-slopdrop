module

public import KiwiLean.SpeyerP2bcSupport.P2bExteriorDiagonal

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Set Polynomial
open scoped BigOperators Classical Polynomial

theorem plusProd_neg_coeff {I : Type*} (A : Finset I) (a : I → ℝ) (i : ℕ) :
    (plusProd A (fun e=>-a e)).coeff i=(-1:ℝ)^i*(plusProd A a).coeff i := by
  have H : plusProd A (fun e=>-a e)=(plusProd A a).comp (C (-1)*X) := by
    change _ = (compRingHom (C (-1)*X)) (plusProd A a)
    simp only [plusProd,map_prod]
    apply Finset.prod_congr rfl
    intro e _
    simp
  rw [H,comp_C_mul_X_coeff,mul_comm]

/-- Fixed-point character numerator for the two diagonal quotient exteriors.
Its coefficient includes the exterior signs. -/
noncomputable def diagonalExteriorSum {n : ℕ} (T : Fin (n+2) → ℝˣ) (ht : Function.Injective T)
    (M : Matroid (Fin (n+2))) (hg : M.E=univ) : BiPoly :=
  ∑ B∈Finset.univ.filter (fun B => M.IsBase B),
    let Q := plusProd (Finset.univ.filter (fun i=>i∉B)) (fun i=>-(T i : ℝ))
    C (C (basisHilbert (torusScalar T) (torusScalar_root_ne T ht) M hg B) * Q) * Q.map C

theorem diagonalExterior_full_complement {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (T : Fin (n+2) → ℝˣ) (ht : Function.Injective T) (i : ℕ) :
    let c := M✶.eRank.toNat
    (((diagonalExteriorSum T ht M hg).coeff c).coeff i) =
      (-1:ℝ)^(i+c) * (∏ x, (T x : ℝ)) * (((axisBi T M).coeff i).coeff M.eRank.toNat) := by
  intro c
  rw [axisBi_top_basis_formula T ht M hg i,diagonalExteriorSum,finsetSum_coeff,finsetSum_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  let L : Finset (Fin (n+2)) := Finset.univ.filter (fun i=>i∈B)
  let R : Finset (Fin (n+2)) := Finset.univ.filter (fun i=>i∉B)
  let a := fun i => (T i : ℝ)
  let W := basisHilbert (torusScalar T) (torusScalar_root_ne T ht) M hg B
  change (((C (C W*plusProd R (fun j=>-a j)) : BiPoly) *
      (plusProd R (fun j=>-a j)).map C).coeff c).coeff i =
      (-1:ℝ)^(i+c)*(∏ x,a x)*(W*(∏ x∈L,(a x)⁻¹)*(plusProd R a).coeff i)
  have hc : R.card=c := by
    have V := congrArg ENat.toNat (Finset.mem_filter.mp hB).2.encard_compl_eq
    rw [hg] at V
    have hu : ↑R=(univ\B : Set (Fin (n+2))) := by ext x; simp [R]
    rw [←hu,encard_coe_eq_coe_finsetCard,ENat.toNat_natCast] at V
    exact V
  have H : (∏ x∈L,a x)*(∏ x∈R,a x)=∏ x,a x := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j=>j∈B) a
  have Hnz : (∏ x∈L,a x)≠0 := Finset.prod_ne_zero_iff.mpr (fun x _ => (T x).ne_zero)
  rw [coeff_separated,plusProd_neg_coeff,plusProd_neg_coeff,←hc,plusProd_top,←H,Finset.prod_inv_distrib,pow_add]
  field_simp

theorem rankTop_diagonalExterior {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (hm : CircuitConnected M) (hc : cleanGround M)
    (T : Fin (n+2) → ℝˣ) (ht : Function.Injective T) :
    let r := M.eRank.toNat
    let c := M✶.eRank.toNat
    (((diagonalExteriorSum T ht M hg).coeff c).coeff r) =
      (-1:ℝ)^(r+c+1) * (∏ x, (T x : ℝ)) * rankTop M := by
  intro r c
  have h := axis_diagonal_rankTop M hg hc T ht
  have he : M.E.Nonempty := by rw [hg]; exact univ_nonempty
  have hcount := connected_component_count_one M hm he
  rw [hcount,pow_one] at h
  rw [diagonalExterior_full_complement M hg T ht r,pow_succ,h]
  ring

#print axioms rankTop_diagonalExterior
end KiwiLean.Speyer.Structure.Cells
