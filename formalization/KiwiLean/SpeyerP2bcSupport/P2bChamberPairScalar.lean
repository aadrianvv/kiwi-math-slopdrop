module

public import KiwiLean.SpeyerP2bcSupport.P2bChamberPairClearing

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {G K : Type*} [AddCommGroup G] [Field K]

noncomputable def evaluatedDenom (φ : LatticeRing G →+* K) (A : List G) : K :=
  φ (chamberDenom A)

theorem scalar_chamber_pair {X : Type*} [Fintype X] (φ : LatticeRing G →+* K)
    (A B : List G) (F : X → ChamberFaceData G)
    (h : ∀ i, (A++B).Perm ((F i).inactive++(F i).active))
    (hA : evaluatedDenom φ A ≠ 0) (hB : evaluatedDenom φ B ≠ 0)
    (C : LatticeRing G)
    (eq : (∑ i, (F i).weight • chamberDenom (F i).inactive) = C) :
    (∑ i, ((F i).weight : K)/evaluatedDenom φ (F i).active) =
      φ C / (evaluatedDenom φ A * evaluatedDenom φ B) := by
  let d := evaluatedDenom φ
  have prod (i : X) : d A * d B = d (F i).inactive * d (F i).active := by
    dsimp [d,evaluatedDenom]
    rw [← map_mul,← map_mul,← chamberDenom_append,← chamberDenom_append, chamberDenom_perm (h i)]
  have nonzero (i : X) : d (F i).active ≠ 0 := by
    intro hz
    exact mul_ne_zero hA hB (by rw [show evaluatedDenom φ A*d B=d A*d B from rfl,prod i,hz,mul_zero])
  have W := congrArg φ eq
  simp only [map_sum,zsmul_eq_mul,map_mul,map_intCast] at W
  rw [← W, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change ((F i).weight : K) / d (F i).active =
    ((F i).weight : K) * d (F i).inactive / (d A*d B)
  have hn : d (F i).inactive ≠ 0 := by
    intro hz
    exact mul_ne_zero hA hB (by rw [show evaluatedDenom φ A*d B=d A*d B from rfl,prod i,hz,zero_mul])
  rw [prod i]
  field_simp [nonzero i,hn]

theorem scalar_weighted_chamber_sum {P : Type*} [Fintype P] [DecidableEq P] (D W Z : P → K)
    (A : P → P → K) (h : ∀ i j, A i j = if i=j then 1/D i else 0) :
    (∑ i,∑ j, W i * Z j * A i j) = ∑ i, W i*Z i / D i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [h,ite_eq_left rfl]
    ring
  · intro j _ hj
    rw [h,ite_eq_right (Ne.symm hj),mul_zero]
  · simp

theorem factor_two_flags {P Q : Type*} [Fintype P] [Fintype Q]
    (weight : Q → K) (u v : Q → P → K) :
    (∑ i, ∑ j, ∑ c, weight c * u c i * v c j) =
      ∑ c, weight c * (∑ i, u c i)*(∑ j, v c j) := by
  calc
    _ = ∑ i, ∑ c, ∑ j, weight c * u c i * v c j := by
      exact Finset.sum_congr rfl (fun i _=>Finset.sum_comm)
    _ = ∑ c, ∑ i, ∑ j, weight c * u c i * v c j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      simp only [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_comm

#print axioms scalar_chamber_pair
#print axioms scalar_weighted_chamber_sum
#print axioms factor_two_flags
end KiwiLean.Speyer.Structure.Cells
