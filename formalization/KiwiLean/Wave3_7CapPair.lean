import KiwiLean.Wave3_7Wedge

/-! Reflection across each vertical integer segment realizes the exact
complementary cap count. The double-counted boundary eliminates one base
coordinate, yielding a positive cap in one lower dimension. -/
namespace KiwiLean.Wave3_7
open Finset
noncomputable section

private abbrev Host (n U k : ℕ) := {w : (Fin n → ℕ) × ℕ //
  (∑ i, w.1 i)+w.2 ≤ U*k}

private def hostEquiv (n U k : ℕ) : Host n U k ≃ Simplex (n+1) (U*k) where
  toFun w := ⟨Fin.cons w.val.2 w.val.1,by simpa [Fin.sum_univ_succ,add_comm] using w.property⟩
  invFun v := ⟨(fun i => v.val i.succ,v.val 0),by
    have := v.property; rw [Fin.sum_univ_succ,add_comm] at this; exact this⟩
  left_inv w := by apply Subtype.ext; exact Prod.ext (funext fun _ => rfl) rfl
  right_inv v := by apply Subtype.ext; funext i; exact Fin.cases rfl (fun _ => rfl) i

private def sumHeight {n U k : ℕ} (P : ℕ) (w : Host n U k) := (∑ i, w.val.1 i)+P*w.val.2

private def lowEquiv (n p U k : ℕ) (hP : 1 ≤ p*U) :
    Cap n 1 p U k ≃ {w : Host n U k // sumHeight (p*U) w ≤ U*k} where
  toFun w := by
    have h : (∑ i, w.val.1 i)+(p*U)*w.val.2 ≤ U*k := by simpa using w.property
    have h' := Nat.mul_le_mul_right w.val.2 hP
    exact ⟨⟨w.val,by simp at h'; omega⟩,h⟩
  invFun w := ⟨w.val.val,by simpa [sumHeight] using w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem flip_iff (P s y K : ℕ) (hP : 2 ≤ P) (h : s+y ≤ K) :
    (P-1)*s+P*y ≤ (P-1)*K ↔ K ≤ s+P*(K-s-y) := by
  have split : (K-s-y)+y+s=K := by omega
  have eq := congrArg (fun t => P*t) split
  simp only [Nat.mul_add] at eq
  have e₁ : (P-1)*s + s = P*s := by rw [← Nat.succ_mul, show (P-1).succ=P by omega]
  have e₂ : (P-1)*K + K = P*K := by rw [← Nat.succ_mul, show (P-1).succ=P by omega]
  omega

private def highEquiv (n p U k : ℕ) (hP : 2 ≤ p*U) :
    Cap n (p*U-1) p U k ≃ {w : Host n U k // U*k ≤ sumHeight (p*U) w} where
  toFun w := by
    let s := ∑ i, w.val.1 i
    have h := w.property
    change (p*U-1)*s + p*U*w.val.2 ≤ (p*U-1)*U*k at h
    have h := h.trans_eq (Nat.mul_assoc (p*U-1) U k)
    have aux := Nat.mul_le_mul_right w.val.2 (Nat.sub_le (p*U) 1)
    have hsy : s+w.val.2 ≤ U*k := Nat.le_of_mul_le_mul_left
      (by rw [Nat.mul_add]; omega : (p*U-1)*(s+w.val.2) ≤ (p*U-1)*(U*k)) (by omega)
    exact ⟨⟨(w.val.1,U*k-s-w.val.2),by change s+_ ≤ _; omega⟩,(flip_iff _ _ _ _ hP hsy).mp h⟩
  invFun w := by
    let s := ∑ i, w.val.val.1 i
    have hh := w.val.property
    change s+w.val.val.2 ≤ U*k at hh
    have hflip : U*k-s-(U*k-s-w.val.val.2)=w.val.val.2 := by omega
    refine ⟨(w.val.val.1,U*k-s-w.val.val.2),?_⟩
    apply Nat.le_trans _ (Nat.mul_assoc (p*U-1) U k).symm.le
    apply (flip_iff _ _ _ _ hP (by change s+_ ≤ _; omega)).mpr
    change U*k ≤ s+p*U*(U*k-s-(U*k-s-w.val.val.2))
    rw [hflip]; exact w.property
  left_inv w := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    change U*k-(∑ i, w.val.1 i)-(U*k-(∑ i, w.val.1 i)-w.val.2) = w.val.2
    have h := w.property
    have h := h.trans_eq (Nat.mul_assoc (p*U-1) U k)
    have aux := Nat.mul_le_mul_right w.val.2 (Nat.sub_le (p*U) 1)
    have hl := Nat.le_of_mul_le_mul_left
      (by rw [Nat.mul_add]; omega : (p*U-1)*((∑ i, w.val.1 i)+w.val.2) ≤ (p*U-1)*(U*k)) (by omega)
    omega
  right_inv w := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · rfl
    have hh := w.val.property
    change U*k-(∑ i, w.val.val.1 i)-(U*k-(∑ i, w.val.val.1 i)-w.val.val.2) = w.val.val.2
    omega

private def boundaryEquiv (n p U k : ℕ) (hP : 1 ≤ p*U) :
    Cap n 1 p U k ≃ {w : Host (n+1) U k // sumHeight (p*U) w = U*k} where
  toFun w := by
    let s := ∑ i, w.val.1 i
    have h : s+p*U*w.val.2 ≤ U*k := by simpa [s] using w.property
    let x : Fin (n+1) → ℕ := Fin.cons (U*k-(s+p*U*w.val.2)) w.val.1
    have eq : (∑ i, x i)+p*U*w.val.2 = U*k := by simp [x,Fin.sum_univ_succ,s] at *; omega
    have le := Nat.mul_le_mul_right w.val.2 hP
    refine ⟨⟨(x,w.val.2),?_⟩,eq⟩
    change (∑ i, x i)+w.val.2 ≤ U*k
    simp at le; omega
  invFun w := by
    refine ⟨(fun i => w.val.val.1 i.succ,w.val.val.2),?_⟩
    have h := w.property
    rw [sumHeight,Fin.sum_univ_succ] at h
    simp only [one_mul]; change (∑ i : Fin n, w.val.val.1 i.succ)+_ ≤ _
    omega
  left_inv w := by apply Subtype.ext; exact Prod.ext (funext fun _ => rfl) rfl
  right_inv w := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    swap; rfl
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    change U*k-((∑ i : Fin n, w.val.val.1 i.succ)+p*U*w.val.val.2) = w.val.val.1 0
    have h := w.property
    rw [sumHeight,Fin.sum_univ_succ] at h; omega

/-- Both counts are actual cap lattice point counts at dilation k. The
ordinary polynomial term is the Ehrhart count of an integral simplex. -/
theorem complementary_cap_count (n p U k : ℕ) (hP : 2 ≤ p*U) :
    Nat.card (Cap (n+1) 1 p U k) + Nat.card (Cap (n+1) (p*U-1) p U k) =
      (U*k+(n+2)).choose (n+2) + Nat.card (Cap n 1 p U k) := by
  classical
  let := Fintype.ofEquiv _ (hostEquiv (n+1) U k).symm
  let V := Host (n+1) U k
  let L : Finset V := univ.filter (fun w => sumHeight (p*U) w ≤ U*k)
  let H : Finset V := univ.filter (fun w => U*k ≤ sumHeight (p*U) w)
  let S : Finset V := univ.filter (fun w => sumHeight (p*U) w = U*k)
  have both : L ∩ H = S := by ext w; simp [L,H,S,le_antisymm_iff]
  have allv : L ∪ H = univ := by ext w; simp [L,H,le_total]
  have e := card_union_add_card_inter L H
  rw [both,allv,card_univ,Fintype.card_congr (hostEquiv (n+1) U k),simplex_count] at e
  rw [Nat.card_congr (lowEquiv _ _ _ _ (by omega)),Nat.card_congr (highEquiv _ _ _ _ hP),
    Nat.card_congr (boundaryEquiv _ _ _ _ (by omega))]
  simpa [L,H,S,Nat.card_eq_fintype_card,Fintype.card_subtype] using e.symm

open Polynomial

private def lowSlices (n p U k : ℕ) (hp : 0 < p) (hU : 0 < U) :
    Cap n 1 p U k ≃ (Σ y : Fin (k/p+1), Simplex n (U*(k-p*y.val))) where
  toFun w := by
    let y := w.val.2
    have le : (∑ i, w.val.1 i)+U*(p*y) ≤ U*k := by simpa [y,mul_assoc,mul_left_comm,mul_comm] using w.property
    have bound := Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans le) hU
    refine ⟨⟨y,Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by simpa [mul_comm] using bound))⟩,w.val.1,?_⟩
    change (∑ i, w.val.1 i) ≤ U*(k-p*y)
    rw [Nat.mul_sub]; omega
  invFun v := by
    have le := v.2.property
    have le := le.trans_eq (Nat.mul_sub ..)
    have hb := (Nat.le_div_iff_mul_le hp).mp (Nat.le_of_lt_succ v.1.isLt)
    have h := Nat.mul_le_mul_left U hb
    simp only [mul_comm v.1.val p] at h
    refine ⟨(v.2.val,v.1.val),?_⟩
    change 1*(∑ i, v.2.val i)+p*U*v.1.val ≤ 1*U*k
    simp only [one_mul,show p*U*v.1.val = U*(p*v.1.val) by ring]
    omega
  left_inv _ := rfl
  right_inv _ := rfl

theorem positive_cap_slices (n p U k : ℕ) (hp : 0<p) (hU : 0<U) :
    Nat.card (Cap n 1 p U k) = ∑ y ∈ range (k/p+1), (U*(k-p*y)+n).choose n := by
  rw [Nat.card_congr (lowSlices n p U k hp hU),Nat.card_eq_fintype_card,Fintype.card_sigma,
    ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun y _ => simplex_count n _

/-- Antidifference evaluated at the scaled variable x/P; the term at the
lower endpoint is therefore a polynomial in P at every fixed residue. -/
def primitiveValue (n : ℕ) (P x : ℚ) : ℚ :=
  ∑ j ∈ range (n+1), (preHilbertPoly ℚ n 0).coeff j * P^j / (j+1) *
    (Polynomial.bernoulli (j+1)).eval x

private theorem primitive_step (n : ℕ) (P x : ℚ) :
    primitiveValue n P (1+x) = primitiveValue n P x + (preHilbertPoly ℚ n 0).eval (P*x) := by
  unfold primitiveValue
  rw [eval_eq_sum_range' (by rw [natDegree_preHilbertPoly]; omega : (preHilbertPoly ℚ n 0).natDegree < n+1)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [bernoulli_eval_one_add]
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_pow]
  field_simp

theorem positive_cap_formula (n p U k : ℕ) (hp : 0<p) (hU : 0<U) :
    (Nat.card (Cap n 1 p U k) : ℚ) =
      primitiveValue n (p*U) (1+(k:ℚ)/p) - primitiveValue n (p*U) ((k%p:ℕ)/ (p:ℚ)) := by
  have pp : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [positive_cap_slices n p U k hp hU,Nat.cast_sum]
  let r : ℚ := (k%p:ℕ)/(p:ℚ)
  let P : ℚ := (p:ℚ)*U
  have telescope (t : ℕ) :
      ∑ y ∈ range t, (preHilbertPoly ℚ n 0).eval (P*(r+y)) =
        primitiveValue n P (r+t) - primitiveValue n P r := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ,ih,Nat.cast_succ,show r+((t:ℚ)+1)=1+(r+t) by ring,primitive_step]
      ring
  have divsum := Nat.mod_add_div k p
  have re : r+(k/p:ℕ) = (k:ℚ)/p := by
    dsimp [r]; field_simp
    exact_mod_cast divsum
  rw [← re,show 1+(r+(k/p:ℕ))=r+((k/p+1 : ℕ):ℚ) by push_cast; ring]
  change _ = primitiveValue n P _ - primitiveValue n P r
  rw [← telescope,← sum_range_reflect]
  apply sum_congr rfl
  intro y hy
  have bound := mem_range.mp hy
  have arg : P*(r+y) = ((U*(k-p*(k/p+1-1-y)) : ℕ):ℚ) := by
    have h' : k-p*(k/p+1-1-y) = k%p + p*y := by
      simp only [Nat.add_sub_cancel,Nat.mul_sub]
      have h := Nat.mul_le_mul_left p (show y ≤ k/p by omega)
      omega
    rw [h']; dsimp [P,r]; push_cast; field_simp
  rw [arg,preHilbertPoly_eq_choose_add_sub ℚ n (Nat.zero_le _),Nat.sub_zero]

/-- The complementary cap's actual dilate count, with both residue terms explicit. -/
theorem complementary_cap_formula (n p U k : ℕ) (hp : 0 < p) (hU : 0 < U)
    (hP : 2 ≤ p*U) :
    (Nat.card (Cap (n+1) (p*U-1) p U k) : ℚ) =
      ((U*k+(n+2)).choose (n+2) : ℚ) +
      primitiveValue n (p*U) (1+(k:ℚ)/p) -
      primitiveValue (n+1) (p*U) (1+(k:ℚ)/p) +
      (primitiveValue (n+1) (p*U) ((k%p:ℕ)/(p:ℚ)) -
        primitiveValue n (p*U) ((k%p:ℕ)/(p:ℚ))) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (complementary_cap_count n p U k hP)
  simp only [Nat.cast_add] at h
  rw [positive_cap_formula n p U k hp hU, positive_cap_formula (n+1) p U k hp hU] at h
  linarith

#print axioms complementary_cap_formula
#print axioms complementary_cap_count
#print axioms positive_cap_formula
end
end KiwiLean.Wave3_7
