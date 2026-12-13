import KiwiLean.P5d.BlockCLT
import KiwiLean.P5d.MeshExcursion

/-! Reconstruction of mesh samples from their normalized increments,
both for a polygonal walk and for an arbitrary continuous path. -/
namespace KiwiLean.P5d
open Finset
noncomputable section

variable {Ω : Type} {K n d m : ℕ}

def meshPrimitive (K : ℕ) (v : Fin K → VectorD d) (i : Fin (K+1)) :=
  (Real.sqrt K)⁻¹ • ∑ j ∈ range i.val, if h : j < K then v ⟨j,h⟩ else 0

theorem meshPrimitive_continuous (K : ℕ) : Continuous (meshPrimitive (d := d) K) := by
  apply continuous_pi
  intro i
  unfold meshPrimitive
  have hh : Continuous (fun v : Fin K → VectorD d ↦
      ∑ j ∈ range i.val, if h : j < K then v ⟨j,h⟩ else 0) := by
    apply continuous_finsetSum
    intro j _
    by_cases hj : j < K
    · simp only [dite_eq_left hj]
      exact continuous_apply _
    · simp only [dite_eq_right hj]
      exact continuous_const
  exact hh.const_smul (Real.sqrt K)⁻¹

theorem meshPrimitive_eq {v : Fin K → VectorD d} {z : Fin (K+1) → VectorD d}
    (h₀ : z 0 = 0)
    (hs : ∀ b : Fin K, z b.succ = z b.castSucc + (Real.sqrt K)⁻¹ • v b) :
    meshPrimitive K v = z := by
  funext i
  induction i using Fin.induction with
  | zero => simp [meshPrimitive,h₀]
  | succ b ih =>
    rw [hs,← ih]
    simp only [meshPrimitive,Fin.val_succ,Fin.val_castSucc,sum_range_succ,dite_eq_left b.isLt,
      smul_add]

def normalizedIncrement (m : ℕ) (b : Fin (m+1)) (f : WalkPath d) :=
  Real.sqrt (m+1:ℕ) • (meshSample m f b.succ - meshSample m f b.castSucc)

theorem normalizedIncrement_measurable (m : ℕ) (b : Fin (m+1)) :
    Measurable (normalizedIncrement (d := d) m b) := by
  have he (i : Fin (m+2)) : Continuous (fun f : WalkPath d ↦ f (meshNode m i)) :=
    continuous_eval_const _
  exact (((he b.succ).sub (he b.castSucc)).const_smul (Real.sqrt (m+1:ℕ))).measurable

theorem primitive_path (m : ℕ) {f : WalkPath d} (hf : f 0 = 0) :
    meshPrimitive (m+1) (fun b ↦ normalizedIncrement m b f) = meshSample m f := by
  apply meshPrimitive_eq
  · have he : meshNode m 0 = 0 := by ext; simp [meshNode]
    rw [meshSample,he,hf]
  · intro b
    rw [normalizedIncrement,inv_smul_smul₀ (by positivity : Real.sqrt (m+1:ℕ) ≠ 0)]
    abel

theorem walk_block_sum (x : ℕ → VectorD d) (n b : ℕ) :
    walk x (n*(b+1)) = walk x (n*b) + ∑ j : Fin n, x (n*b+j.val) := by
  unfold walk
  rw [Nat.mul_succ,sum_range_add]
  exact congrArg ((∑ j ∈ range (n*b), x j) + ·)
    (Fin.sum_univ_eq_sum_range (fun j ↦ x (n*b+j)) n).symm

theorem primitive_walk (m n : ℕ) (X : Ω → ℕ → VectorD d) (ω : Ω) :
    meshPrimitive (m+1) (blockSums (m+1) n X ω) =
      meshSample m (polygonal ((m+1)*n) (X ω)) := by
  apply meshPrimitive_eq
  · rw [meshSample_walk]
    simp [walk]
  · intro b
    rw [meshSample_walk,meshSample_walk,Fin.val_succ,Fin.val_castSucc,walk_block_sum,
      smul_add,blockSums,smul_smul,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),
      mul_inv]

#print axioms primitive_path
#print axioms primitive_walk
end
end KiwiLean.P5d
