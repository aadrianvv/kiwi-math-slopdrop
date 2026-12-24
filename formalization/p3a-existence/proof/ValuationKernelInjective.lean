import ClippedTailBridge
namespace KiwiLean.P3a
open scoped BigOperators

theorem valuationProduct_add (S : Finset ℕ) (u v : S → ℕ) :
    valuationProduct S (u+v) = valuationProduct S u * valuationProduct S v := by
  simp only [valuationProduct,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

/-- On the nonnegative valuation lattice convolution by the weight
polynomial is injective, even when it has zero constant coefficient. -/
theorem valuation_weight_kernel_injective {J : Type*} [Fintype J] [Nonempty J]
    (w : J→ℕ) (hw : ∀ i, 0<w i)
    (S : Finset ℕ) (hS : ∀ p∈S,p.Prime) (hW : ∀ i,(w i).primeFactors⊆S)
    (f : (S→ℕ)→ℝ)
    (h : ∀ v, (∑ i, if valuationVector S (w i)≤v then f (v-valuationVector S (w i)) else 0)=0) :
    ∀ v, f v=0 := by
  classical
  let W := Finset.univ.image w
  have hWn : W.Nonempty := Finset.univ_nonempty.image w
  let k := W.min' hWn
  obtain ⟨i₀,_,hki⟩ := Finset.mem_image.mp (Finset.min'_mem W hWn)
  have hk : 0<k := by change 0<W.min' hWn; rw [← hki]; exact hw i₀
  let a := valuationVector S k
  have ha : valuationProduct S a=k := by
    change valuationProduct S (valuationVector S (W.min' hWn))=W.min' hWn
    rw [←hki,valuationProduct_vector S (hw i₀).ne' (hW i₀)]
  have hmin (i : J) : k≤w i :=
    Finset.min'_le W _ (Finset.mem_image_of_mem w (Finset.mem_univ _))
  have hs : ∀ n : ℕ, ∀ v, valuationProduct S v = n → f v=0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hn
      have H := h (v+a)
      have terms (i : J) : (if valuationVector S (w i)≤v+a
        then f (v+a-valuationVector S (w i)) else 0) = if w i=k then f v else 0 := by
        by_cases he : w i=k
        · rw [ite_eq_left he,he]
          have hle : a≤v+a := by
            intro p
            change a p≤v p+a p
            omega
          rw [ite_eq_left hle]
          congr 1
          funext p
          change v p+a p-a p=v p
          omega
        · rw [ite_eq_right he]
          split_ifs with hh
          · let y := v+a-valuationVector S (w i)
            have eqv : y+valuationVector S (w i)=v+a := by
              funext p
              have hh' : valuationVector S (w i) p≤v p+a p := hh p
              change v p+a p-valuationVector S (w i) p+valuationVector S (w i) p=v p+a p
              omega
            have Hp := congrArg (valuationProduct S) eqv
            rw [valuationProduct_add,valuationProduct_add,ha,hn,valuationProduct_vector S (hw i).ne' (hW i)] at Hp
            have hl : valuationProduct S y<n := by
              by_contra! hle
              have hn0 : 0 < n := hn ▸ valuationProduct_pos S hS v
              have hlt : n*k < n*w i := Nat.mul_lt_mul_of_pos_left
                (lt_of_le_of_ne (hmin i) (Ne.symm he)) hn0
              exact (not_lt_of_ge ((Nat.mul_le_mul_right (w i) hle).trans_eq Hp)) hlt
            exact ih _ hl y rfl
          · rfl
      simp_rw [terms] at H
      rw [← Finset.sum_filter,Finset.sum_const] at H
      have hpos : 0 < (Finset.univ.filter (fun i => w i=k)).card :=
        Finset.card_pos.mpr ⟨i₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hki⟩⟩
      rw [nsmul_eq_mul] at H
      exact (mul_eq_zero.mp H).resolve_left (by exact_mod_cast hpos.ne')
  exact fun v => hs _ v rfl

#print axioms valuation_weight_kernel_injective
end KiwiLean.P3a
