import KiwiLean.S0047.NarrowPositiveAverage
/-! Simultaneous all-column positivity after a single global content filter. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open Matrix Finset

theorem append_permute_top {a r : ℕ} (f : Fin a→ℝ) (u : Fin r→ℝ) (g : Equiv.Perm (Fin r)) :
    (vandermonde (Fin.append f (u ∘ g))).det=(((Equiv.Perm.sign g:ℤ):ℝ))*(vandermonde (Fin.append f u)).det := by
  have E : (vandermonde (u ∘ g)).det=(((Equiv.Perm.sign g:ℤ):ℝ))*(vandermonde u).det := Matrix.det_permute g (vandermonde u)
  have P (i) : (∏ j,((u ∘ g) j-f i))=∏ j,(u j-f i) := Equiv.prod_comp g (fun j=>u j-f i)
  rw [det_append_blocks,det_append_blocks,E]; simp_rw [P]; ring

theorem positive_column_certificate {K A : Type*} [Fintype K] [DecidableEq K] [Fintype A]
    (b r : K→ℕ) (f : ∀ k,Fin (b k)→ℝ) (u : A→∀ k,Fin (r k)→ℝ) (e : (∀ k,Equiv.Perm (Fin (r k)))→Equiv.Perm A)
    (move : ∀ g a k,u (e g a) k=u a k ∘ g k) (hf : ∀ k,StrictMono (f k)) (hfu : ∀ a k i j,f k i<u a k j)
    (a₀ : A) (ha : ∀ k,Function.Injective (u a₀ k)) :
    0<∑ a,(∏ k,∏ i,(u a k i)^i.val)*(∏ k,(vandermonde (Fin.append (f k) (u a k))).det) := by
  classical
  let s (g : ∀ k,Equiv.Perm (Fin (r k))) : ℝ := ∏ k,((Equiv.Perm.sign (g k):ℤ):ℝ)
  let W (a : A) := ∏ k,∏ i,(u a k i)^i.val
  let D (a : A) := ∏ k,(vandermonde (Fin.append (f k) (u a k))).det
  have hD (g a) : D (e g a)=s g*D a := by dsimp only [s,D]; simp_rw [move,append_permute_top]; rw [Finset.prod_mul_distrib]
  have hW (a : A) : (∑ g,s g*W (e g a))=∏ k,(vandermonde (u a k)).det := by
    rw [←top_column_orbits r (u a)]; apply Finset.sum_congr rfl; intro g _
    dsimp only [s,W]; simp_rw [move]; rw [Finset.prod_mul_distrib]; rfl
  refine positive_character_weight e s W D hD ?_ a₀ ?_
  · intro a; rw [hW]; change 0 ≤ (∏ k,(vandermonde (Fin.append (f k) (u a k))).det)*_
    rw [←Finset.prod_mul_distrib]; exact Finset.prod_nonneg (fun k _ => joint_column_nonnegative (f k) (u a k) (hf k) (hfu a k))
  · rw [hW]; change 0 < (∏ k,(vandermonde (Fin.append (f k) (u a₀ k))).det)*_
    rw [←Finset.prod_mul_distrib]; exact Finset.prod_pos (fun k _ => joint_column_positive (f k) (u a₀ k) (hf k) (hfu a₀ k) (ha k))
#print axioms positive_column_certificate
end
end KiwiLean.S0047.Slonim
