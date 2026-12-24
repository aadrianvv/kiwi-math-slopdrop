import KiwiLean.R411.ChebyshevNodes

/-! # The normalization at the interpolation nodes

The Chebyshev differential equation gives the signed value of the
normalized derivative at a node in terms of its deleted product.
-/
namespace KiwiLean.R411.Central
open NearLarge
open Spline (D D_step)

variable {n k : ℕ} {z : Fin (n-k-1) → ℝ}

theorem V_identity (hk : k < n) (t : ℝ) :
    normalizedV n k t = coord (scale n k) t * normalizedQ n k t +
      width (scale n k) t * deriv (normalizedQ n k) t / (2*k+1) := by
  have hn : 0 < n := by omega
  have hb := scale_pos hk
  have hd : 0 < D n k := by unfold D; positivity
  have hd' : 0 < D n (k+1) := by unfold D; positivity
  have he := chebJet_equation n k k t
  rw [normalizedQ_deriv,normalizedQ,normalizedV,width_coord hb]
  field_simp
  linear_combination chebJet n k k t * D_step hk + D n k * he

theorem V_at_node (hk : k < n) (hz : ∀ i, 0 < z i) (hq : Q z = normalizedQ n k)
    (i : Fin (n-k-1)) :
    normalizedV n k (z i) =
      -(z i) * nodeWeight z k (scale n k) i * deleted z i (z i) := by
  have hi := hz i
  rw [V_identity hk,← hq,node_split z i,node_deriv_split z i,
    div_self hi.ne',sub_self,zero_mul,zero_mul,mul_zero,add_zero,zero_add]
  unfold nodeWeight width
  field_simp

theorem node_Q_zero {m : ℕ} {u : Fin m → ℝ} (hz : ∀ j, 0 < u j) (i : Fin m) :
    Q u (u i) = 0 := by
  rw [node_split u i,div_self (hz i).ne',sub_self,zero_mul]

theorem other_deleted_zero {m : ℕ} {u : Fin m → ℝ} (hz : ∀ j, 0 < u j)
    {i j : Fin m} (h : i ≠ j) : deleted u j (u i) = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
    (by rw [div_self (hz i).ne',sub_self])

theorem node_ratio {Y : ℝ → ℝ}
    (hy : ∀ j, |Y (z j)| ≤ |normalizedV n k (z j)|) :
    ∃ v : Fin (n-k-1) → ℝ, (∀ j, |v j| ≤ 1) ∧
      ∀ j, Y (z j) = v j * normalizedV n k (z j) := by
  have aux (a b : ℝ) (h : |a| ≤ |b|) : |a/b| ≤ 1 ∧ a = a/b*b := by
    rcases eq_or_ne b 0 with rfl|hb
    · simp at h
      simp [h]
    rw [abs_div,div_le_one (abs_pos.mpr hb),div_mul_cancel₀ _ hb]
    exact ⟨h,rfl⟩
  exact ⟨fun j => Y (z j)/normalizedV n k (z j),
    fun j => (aux _ _ (hy j)).1,fun j => (aux _ _ (hy j)).2⟩

#print axioms V_at_node
#print axioms node_ratio
end KiwiLean.R411.Central
