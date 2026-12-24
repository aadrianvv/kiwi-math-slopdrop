import KiwiLean.S0047.NarrowVandermondeAppend
/-! The simultaneous alternating average of a positive-weight global family is strictly positive. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open Matrix Finset

theorem positive_character_weight {G X : Type*} [Fintype G] [Fintype X] (e : G→Equiv.Perm X) (s:G→ℝ) (W D : X→ℝ)
    (H : ∀ g x,D (e g x)=s g*D x) (h : ∀ x,0≤D x*(∑ g,s g*W (e g x))) (i : X) (h' : 0<D i*(∑ g,s g*W (e g i))) :
    0<∑ x,W x*D x := by
  classical
  have pos := Finset.sum_pos' (fun x (_ : x∈(univ:Finset X))=>h x) ⟨i,Finset.mem_univ _,h'⟩
  have E : (∑ x,D x*(∑ g,s g*W (e g x)))=(Fintype.card G:ℝ)*(∑ x,W x*D x) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have B (g) : (∑ x,D x*(s g*W (e g x)))=∑ x,W x*D x := by
      rw [←Equiv.sum_comp (e g) (fun x=>W x*D x)]; apply Finset.sum_congr rfl; intro x _; rw [H]; ring
    simp only [B,Finset.sum_const,Finset.card_univ,nsmul_eq_mul];rw [Finset.mul_sum]
  rw [E] at pos; by_contra hn; exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt hn))) pos

set_option maxHeartbeats 600000 in
theorem top_column_orbits {K : Type*} [Fintype K] [DecidableEq K] (r : K→ℕ) (u : ∀ k,Fin (r k)→ℝ) :
    (∑ g : ∀ k,Equiv.Perm (Fin (r k)),∏ k,((Equiv.Perm.sign (g k):ℤ):ℝ)*(∏ i,(u k ((g k) i))^i.val))=∏ k,(vandermonde (u k)).det := by
  let W:=fun (k:K)(g:Equiv.Perm (Fin (r k)))=>(((Equiv.Perm.sign g:ℤ):ℝ)*(∏i,(u k (g i))^i.val))
  change (∑g : (∀ k:K,Equiv.Perm (Fin (r k))),∏k:K,W k (g k))=_
  rw [←Fintype.prod_sum W]; apply Finset.prod_congr rfl; intro k _
  rw [Matrix.det_apply'];rfl
#print axioms positive_character_weight
end
end KiwiLean.S0047.Slonim
