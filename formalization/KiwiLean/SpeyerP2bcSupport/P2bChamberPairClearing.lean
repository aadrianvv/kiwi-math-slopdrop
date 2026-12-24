module

public import KiwiLean.SpeyerP2bcSupport.P2bLatticeDifference

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {G : Type*} [AddCommGroup G]
abbrev LatticeRing (G : Type*) := AddMonoidAlgebra ℤ G

noncomputable def chamberDenom (L : List G) : LatticeRing G :=
  (L.map fun a => 1 - AddMonoidAlgebra.single a 1).prod

theorem chamberDenom_append (L K : List G) :
    chamberDenom (L++K) = chamberDenom L * chamberDenom K := by
  simp [chamberDenom,List.prod_append]

theorem chamberDenom_perm {L K : List G} (h : L.Perm K) :
    chamberDenom L = chamberDenom K := (h.map _).prod_eq

theorem latticeDifference_coeff (a : G) (f : LatticeRing G) :
    latticeDifference a f.coeff =
      (((1 : LatticeRing G)-AddMonoidAlgebra.single a 1)*f).coeff := by
  funext x
  change f.coeff x - f.coeff (x-a) = ((1-AddMonoidAlgebra.single a 1)*f).coeff x
  rw [sub_mul,one_mul,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_single_mul_apply,one_mul]
  simp only [sub_eq_add_neg,add_comm (-a) x]

theorem latticeDifferences_coeff (L : List G) (f : LatticeRing G) :
    latticeDifferences L f.coeff = (chamberDenom L * f).coeff := by
  induction L with
  | nil => simp [chamberDenom]
  | cons a L ih =>
      rw [latticeDifferences_cons,ih,latticeDifference_coeff]
      simp only [chamberDenom,List.map_cons,List.prod_cons,mul_assoc]

theorem latticeDelta_coeff : (latticeDelta : G → ℤ) = (1 : LatticeRing G).coeff := by
  funext x
  rw [AddMonoidAlgebra.one_def,AddMonoidAlgebra.coeff_single]
  by_cases hx : x=0
  · subst x; simp [latticeDelta,latticeIndicator]
  · simp [latticeDelta,latticeIndicator,hx]

theorem latticeDifferences_delta (L : List G) :
    latticeDifferences L latticeDelta = (chamberDenom L).coeff := by
  rw [latticeDelta_coeff,latticeDifferences_coeff,mul_one]

structure ChamberFaceData (G : Type*) [AddCommGroup G] where
  active : List G
  inactive : List G
  normal : G → ℤ
  weight : ℤ
  clear : latticeDifferences active normal = latticeDelta

theorem chamber_clear_face (A : List G) (F : ChamberFaceData G)
    (h : A.Perm (F.inactive++F.active)) :
    latticeDifferences A F.normal = (chamberDenom F.inactive).coeff := by
  rw [latticeDifferences_perm h,latticeDifferences_append,F.clear,latticeDifferences_delta]

theorem chamber_clear_face_sum {X : Type*} [Fintype X] (A : List G)
    (F : X → ChamberFaceData G) (h : ∀ i, A.Perm ((F i).inactive++(F i).active))
    (C : G → ℤ) (euler : (∑ i, (F i).weight • (F i).normal) = C) :
    (∑ i, (F i).weight • chamberDenom (F i).inactive).coeff = latticeDifferences A C := by
  rw [← euler,map_sum]
  simp only [map_smul,chamber_clear_face _ _ (h _)]
  funext x
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_smul_apply,Finset.sum_apply,Pi.smul_apply]

theorem chamber_clear_offdiag {X : Type*} [Fintype X] (A : List G)
    (F : X → ChamberFaceData G) (h : ∀ i, A.Perm ((F i).inactive++(F i).active))
    (C : AddSubmonoid G) (euler : (∑ i, (F i).weight • (F i).normal) = latticeIndicator C)
    (a : G) (ham : a ∈ A) (ha : a ∈ C) (han : -a ∈ C) :
    (∑ i, (F i).weight • chamberDenom (F i).inactive) = 0 := by
  apply AddMonoidAlgebra.coeff_injective
  ext x
  have H := congrFun (chamber_clear_face_sum A F h _ euler) x
  rw [latticeDifferences_kill_if_mem A ham ha han] at H
  exact H

theorem chamber_clear_diag {X : Type*} [Fintype X] (A B : List G)
    (F : X → ChamberFaceData G) (h : ∀ i, A.Perm ((F i).inactive++(F i).active))
    (C : G → ℤ) (euler : (∑ i, (F i).weight • (F i).normal) = C)
    (hdup : A.Perm (B++B)) (hC : latticeDifferences B C = latticeDelta) :
    (∑ i, (F i).weight • chamberDenom (F i).inactive) = chamberDenom B := by
  apply AddMonoidAlgebra.coeff_injective
  ext x
  have H := chamber_clear_face_sum A F h _ euler
  rw [latticeDifferences_perm hdup,latticeDifferences_append,hC,latticeDifferences_delta] at H
  exact congrFun H x

#print axioms chamber_clear_diag
#print axioms chamber_clear_offdiag
end KiwiLean.Speyer.Structure.Cells
