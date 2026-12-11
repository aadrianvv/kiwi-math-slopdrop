import KiwiLean.FeigenbaumLimit.Wave11FInertia

namespace KiwiLean.Wave11F
open scoped Matrix BigOperators RealInnerProductSpace
open Matrix
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (p : V → Prop) [DecidablePred p]

def padFun : ({i // p i} → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := fun f i => if h : p i then f ⟨i,h⟩ else 0
  map_add' f g := by funext i; by_cases h : p i <;> simp [h]
  map_smul' c f := by funext i; by_cases h : p i <;> simp [h]

omit [Fintype V] [DecidableEq V] in
theorem padFun_apply (f : {i // p i} → ℝ) (i : V) :
    padFun p f i=if h : p i then f ⟨i,h⟩ else 0 := rfl

def restrictFun : (V → ℝ) →ₗ[ℝ] ({i // p i} → ℝ) :=
  LinearMap.pi (fun i => LinearMap.proj i.val)

omit [Fintype V] [DecidableEq V] in
theorem restrictFun_padFun (f : {i // p i} → ℝ) :
    restrictFun p (padFun p f)=f := by
  funext i
  exact dite_eq_left i.prop

def padEuclidean : EuclideanSpace ℝ {i // p i} →ₗ[ℝ] EuclideanSpace ℝ V :=
  ((WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toLinearMap.comp (padFun p)).comp
    (WithLp.linearEquiv 2 ℝ ({i // p i} → ℝ)).toLinearMap

def restrictEuclidean : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ {i // p i} :=
  ((WithLp.linearEquiv 2 ℝ ({i // p i} → ℝ)).symm.toLinearMap.comp (restrictFun p)).comp
    (WithLp.linearEquiv 2 ℝ (V → ℝ)).toLinearMap

omit [Fintype V] [DecidableEq V] in
theorem padEuclidean_apply (f : EuclideanSpace ℝ {i // p i}) (i : V) :
    padEuclidean p f i=if h : p i then f ⟨i,h⟩ else 0 := rfl

omit [Fintype V] [DecidableEq V] [DecidablePred p] in
theorem restrictEuclidean_apply (f : EuclideanSpace ℝ V) (i : {i // p i}) :
    restrictEuclidean p f i=f i.val := rfl

omit [Fintype V] [DecidableEq V] in
theorem padEuclidean_inj : Function.Injective (padEuclidean p) := by
  intro f g h
  ext i
  have H := congrFun (congrArg (WithLp.ofLp (p:=2)) h) i.val
  simpa only [padEuclidean_apply,dite_eq_left i.prop] using H

omit [Fintype V] [DecidableEq V] in
theorem pad_restrict_of_zero (f : EuclideanSpace ℝ V) (h : ∀ i,¬p i → f i=0) :
    padEuclidean p (restrictEuclidean p f)=f := by
  ext i
  rw [padEuclidean_apply]
  by_cases hi : p i
  · rw [dite_eq_left hi,restrictEuclidean_apply]
  · rw [dite_eq_right hi,h i hi]

omit [DecidableEq V] in
theorem sum_pad (g : V → ℝ) (f : EuclideanSpace ℝ {i // p i}) :
    (∑ i : V,g i*padEuclidean p f i)=∑ i : {i // p i},g i.val*f i := by
  classical
  rw [←Finset.sum_filter_add_sum_filter_not (s:=Finset.univ) (p:=p)]
  have H : (∑ i ∈ Finset.univ.filter (fun i => ¬p i),g i*padEuclidean p f i)=0 := by
    exact Finset.sum_eq_zero (fun i hi => by rw [padEuclidean_apply,dite_eq_right (Finset.mem_filter.mp hi).2,mul_zero])
  rw [H,add_zero]
  let e : ↥((Finset.univ : Finset V).filter p) ≃ {i // p i} :=
    Equiv.subtypeEquivRight (fun i => by simp)
  have he := Fintype.sum_equiv e (fun i => g i.val*padEuclidean p f i.val)
    (fun i => g i.val*f i) (fun i => by
      change g i.val*padEuclidean p f i.val=g i.val*f (e i)
      rw [padEuclidean_apply,dite_eq_left (Finset.mem_filter.mp i.prop).2]
      rfl)
  rw [Finset.univ_eq_attach] at he
  exact (Finset.sum_attach (Finset.univ.filter p) (fun i : V => g i*padEuclidean p f i)).symm.trans he

omit [DecidableEq V] in
theorem pad_inner (u v : EuclideanSpace ℝ {i // p i}) :
    ⟪padEuclidean p u,padEuclidean p v⟫=⟪u,v⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct]
  rw [sum_pad p _ u]
  apply Finset.sum_congr rfl
  intro i _
  rw [padEuclidean_apply,dite_eq_left i.prop]

theorem pad_quad (A : Matrix V V ℝ) (u : EuclideanSpace ℝ {i // p i}) :
    matrixQuad A (padEuclidean p u)=matrixQuad (A.submatrix Subtype.val Subtype.val) u := by
  simp only [matrixQuad,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,Matrix.ofLp_toLpLin,Matrix.toLin'_apply]
  rw [sum_pad p _ u]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct,sum_pad]
  rfl

#print axioms pad_quad
end
end KiwiLean.Wave11F
