import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace KiwiLean.Wave59_2

open scoped BigOperators

/-- Total positivity of order two, allowing all non-strict minors. -/
def TP2 {ι κ : Type*} [LT ι] [LT κ] (A : ι → κ → ℚ) : Prop :=
  ∀ i j k l, i < j → k < l → A i l * A j k ≤ A i k * A j l

def dotProductOn {ι : Type*} (s : Finset ι) (u v : ι → ℚ) : ℚ :=
  ∑ k ∈ s, u k * v k

/-- The 2 by 2 Cauchy–Binet identity in a symmetrized finite-sum form. -/
theorem symmetrized_det {ι : Type*} (s : Finset ι) (a b c d : ι → ℚ) :
    2 * (dotProductOn s a c * dotProductOn s b d -
      dotProductOn s a d * dotProductOn s b c) =
    ∑ i ∈ s, ∑ j ∈ s, (a i*b j-a j*b i)*(c i*d j-c j*d i) := by
  have h (f g : ι → ℚ) :
      (∑ i ∈ s, ∑ j ∈ s, f i * g j) =
        (∑ i ∈ s, f i) * (∑ j ∈ s, g j) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
  have hex (i j : ι) :
      (a i*b j-a j*b i)*(c i*d j-c j*d i) =
        (a i*c i)*(b j*d j) - (a i*d i)*(b j*c j) -
        (b i*c i)*(a j*d j) + (b i*d i)*(a j*c j) := by ring
  simp only [hex, Finset.sum_add_distrib, Finset.sum_sub_distrib, h, dotProductOn]
  ring

theorem tp2_product {ι κ σ : Type*} [LinearOrder ι] [LT κ] [LT σ]
    (s : Finset ι) (A : κ → ι → ℚ) (B : ι → σ → ℚ)
    (ha : TP2 A) (hb : TP2 B) :
    TP2 (fun i k => dotProductOn s (A i) (fun t => B t k)) := by
  intro i j k l hij hkl
  have he := symmetrized_det s (A i) (A j) (fun t => B t k) (fun t => B t l)
  have hp : 0 ≤ ∑ x ∈ s, ∑ y ∈ s,
      (A i x*A j y-A i y*A j x)*(B x k*B y l-B y k*B x l) := by
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro y _
    rcases lt_trichotomy x y with xy | rfl | yx
    · exact mul_nonneg (sub_nonneg.mpr (ha i j x y hij xy))
        (sub_nonneg.mpr (by simpa [mul_comm] using hb x y k l xy hkl))
    · simp
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha i j y x hij yx))
        (sub_nonpos.mpr (by simpa [mul_comm] using hb y x k l yx hkl))
  rw [← he] at hp
  linarith

theorem variable_diagonal
    {aLo aHi CLo C CHi δLo δHi : ℚ}
    (haLo : 0 ≤ aLo) (haHi : 0 ≤ aHi)
    (hCHi : 0 ≤ CHi)
    (hδHi : 0 ≤ δHi) (hδ : δHi ≤ δLo)
    (hcross : CLo*aHi ≤ CHi*aLo) (hfixed : CLo*CHi ≤ C^2) :
    (CLo-δLo*aLo)*(CHi+δHi*aHi) ≤ C^2 := by
  have hδLo : 0 ≤ δLo := hδHi.trans hδ
  have hlin : δHi*(CLo*aHi) ≤ δLo*(CHi*aLo) :=
    (mul_le_mul_of_nonneg_left hcross hδHi).trans
      (mul_le_mul_of_nonneg_right hδ (mul_nonneg hCHi haLo))
  have hquad := mul_nonneg (mul_nonneg hδLo haLo) (mul_nonneg hδHi haHi)
  nlinarith only [hlin, hquad, hfixed]

#print axioms tp2_product
#print axioms variable_diagonal


/-- The usual adjacent log-concavity conditions on a bilateral sequence. -/
structure LogConcave (a : ℤ → ℚ) : Prop where
  nonneg : ∀ i, 0 ≤ a i
  convex_support : ∀ i j k, i ≤ j → j ≤ k → 0 < a i → 0 < a k → 0 < a j
  adjacent : ∀ i, a (i-1)*a (i+1) ≤ a i*a i

theorem adjacent_cross {a : ℤ → ℚ} (ha : LogConcave a) (i j : ℤ) (hij : i ≤ j) :
    a (i-1)*a (j+1) ≤ a i*a j := by
  by_cases hs : 0 < a (i-1) ∧ 0 < a (j+1)
  · have hpos (k : ℤ) (h1 : i-1 ≤ k) (h2 : k ≤ j+1) := ha.convex_support _ _ _ h1 h2 hs.1 hs.2
    have aux (r : ℕ) (hr : i+(r:ℤ) ≤ j) :
        a (i-1)*a (i+(r:ℤ)+1) ≤ a i*a (i+(r:ℤ)) := by
      induction r with
      | zero => simpa using ha.adjacent i
      | succ r ih =>
        push_cast at hr ⊢
        have hprev := ih (by omega)
        let k := i+(r:ℤ)
        have h1 := mul_le_mul_of_nonneg_right hprev (ha.nonneg (k+1+1))
        have h2 : a k*a (k+1+1) ≤ a (k+1)*a (k+1) := by simpa using ha.adjacent (k+1)
        have h3 := mul_le_mul_of_nonneg_left h2 (ha.nonneg i)
        apply le_of_mul_le_mul_right _ (hpos (k+1) (by omega) (by omega))
        rw [show i + ((r : ℤ) + 1) = k + 1 by dsimp [k]; omega]
        change a (i-1)*a (k+1+1)*a (k+1) ≤ a i*a (k+1)*a (k+1)
        calc
          _ = (a (i-1)*a (k+1))*a (k+1+1) := by ring
          _ ≤ (a i*a k)*a (k+1+1) := h1
          _ = a i*(a k*a (k+1+1)) := by ring
          _ ≤ _ := by simpa [mul_assoc] using h3
    have he : i+((j-i).toNat : ℤ) = j := by omega
    simpa only [he] using aux (j-i).toNat (by omega)
  · push Not at hs
    have hz : a (i-1) = 0 ∨ a (j+1) = 0 := by
      by_cases h : 0 < a (i-1)
      · exact Or.inr (le_antisymm (hs h) (ha.nonneg _))
      · exact Or.inl (le_antisymm (le_of_not_gt h) (ha.nonneg _))
    rcases hz with h | h
    · rw [h,zero_mul]; exact mul_nonneg (ha.nonneg _) (ha.nonneg _)
    · rw [h,mul_zero]; exact mul_nonneg (ha.nonneg _) (ha.nonneg _)

theorem balanced_products {a : ℤ → ℚ} (ha : LogConcave a)
    {i j k l : ℤ} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hs : i+l=j+k) :
    a i * a l ≤ a j * a k := by
  have aux (r : ℕ) (i l : ℤ) (hr : j-i = r) (hij : i ≤ j)
      (hkl : k ≤ l) (hs : i+l = j+k) : a i*a l ≤ a j*a k := by
    induction r generalizing i l with
    | zero =>
      have e1 : i = j := by omega
      have e2 : l = k := by omega
      rw [e1,e2]
    | succ r ih =>
      have h := adjacent_cross ha (i+1) (l-1) (by omega)
      have hh : a i*a l ≤ a (i+1)*a (l-1) := by simpa using h
      exact hh.trans (ih (i+1) (l-1) (by omega) (by omega) (by omega) (by omega))
  exact aux (j-i).toNat i l (by omega) hij hkl hs

theorem toeplitz_tp2 {a : ℤ → ℚ} (ha : LogConcave a) :
    TP2 (fun (i j : ℤ) => a (i-j)) := by
  intro i j k l hij hkl
  by_cases h : i-k ≤ j-l
  · exact balanced_products ha (by omega) h (by omega) (by omega)
  · rw [mul_comm (a (i-k))]
    exact balanced_products ha (by omega) (by omega) (by omega) (by omega)

#print axioms toeplitz_tp2


def convolution (a b : ℤ → ℚ) (t : ℕ) (k : ℤ) : ℚ :=
  ∑ j ∈ Finset.range (t+1), a (k-(j:ℤ))*b j

theorem convolution_adjacent {a b : ℤ → ℚ} (ha : LogConcave a) (hb : LogConcave b)
    (t : ℕ) (hneg : b (-1) = 0) (hpos : b ((t:ℤ)+1) = 0) (k : ℤ) :
    convolution a b t (k-1)*convolution a b t (k+1) ≤
      convolution a b t k*convolution a b t k := by
  let A (i : ℤ) (j : ℕ) := a (i-(j:ℤ))
  let B (i : ℕ) (j : ℤ) := b ((i:ℤ)-j)
  have hA : TP2 A := by
    intro i j k l hij hkl
    exact toeplitz_tp2 ha i j (k:ℤ) (l:ℤ) hij (by exact_mod_cast hkl)
  have hB : TP2 B := by
    intro i j k l hij hkl
    exact toeplitz_tp2 hb (i:ℤ) (j:ℤ) k l (by exact_mod_cast hij) hkl
  let M (i j : ℤ) := dotProductOn (Finset.range (t+2)) (A i) (fun x => B x j)
  have hm : TP2 M := tp2_product _ _ _ hA hB
  have h0 (i : ℤ) : M i 0 = convolution a b t i := by
    simp only [M,A,B,dotProductOn,convolution,sub_zero]
    rw [Finset.sum_range_succ]
    push_cast
    rw [hpos,mul_zero,add_zero]
  have h1 (i : ℤ) : M i 1 = convolution a b t (i-1) := by
    simp only [M,A,B,dotProductOn,convolution]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,zero_sub,hneg,mul_zero,add_zero]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    congr 2 <;> omega
  have h := hm k (k+1) 0 1 (by omega) (by omega)
  simpa only [h0,h1,add_sub_cancel_right] using h

theorem convolution_cross {a b : ℤ → ℚ} (ha : LogConcave a)
    (hb : ∀ j : ℤ, 0 ≤ b j) (t : ℕ) (k : ℤ) :
    convolution a b t (k-1) * a (k+1) ≤ convolution a b t (k+1) * a (k-1) := by
  unfold convolution
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j = 0
  · subst j
    simp only [Nat.cast_zero,sub_zero]; ring_nf; rfl
  · have h := toeplitz_tp2 ha (k-1) (k+1) 0 (j:ℤ) (by omega) (by omega)
    simp only [sub_zero] at h
    calc
      _ = (a (k-1-(j:ℤ))*a (k+1))*b j := by ring
      _ ≤ (a (k-1)*a (k+1-(j:ℤ)))*b j := mul_le_mul_of_nonneg_right h (hb j)
      _ = _ := by ring

#print axioms convolution_adjacent
#print axioms convolution_cross


def patch (b : ℤ → ℚ) (v : ℚ) (j : ℤ) : ℚ := if j=0 then v else b j

theorem patch_logconcave {b : ℤ → ℚ} (hb : LogConcave b) (hzero : b 0 = 1)
    (hl : ∀ i < 0, b i = 0) {v : ℚ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    LogConcave (patch b v) := by
  have hn (i : ℤ) : 0 ≤ patch b v i := by
    unfold patch
    split
    · exact hv
    · exact hb.nonneg i
  have he (i : ℤ) : patch b v i ≤ b i := by
    unfold patch
    split
    · rename_i h; subst i; simpa [hzero] using hv'
    · exact le_rfl
  refine ⟨hn,?_,?_⟩
  · intro i j k hij hjk hi hk
    by_cases h : j = 0
    · subst j
      by_cases hh : i = 0
      · simpa [hh] using hi
      · have hlt : i < 0 := by omega
        simp [patch,hh,hl i hlt] at hi
    · rw [patch,ite_eq_right h]
      exact hb.convex_support i j k hij hjk (hi.trans_le (he i)) (hk.trans_le (he k))
  · intro j
    by_cases h : j=0
    · subst j
      have hz : patch b v (0-1) = 0 := by simp [patch,hl (-1) (by decide)]
      rw [hz,zero_mul]
      exact mul_nonneg (hn 0) (hn 0)
    · calc
        _ ≤ b (j-1)*b (j+1) :=
          mul_le_mul (he _) (he _) (hn _) (hb.nonneg _)
        _ ≤ b j*b j := hb.adjacent j
        _ = _ := by simp [patch,h]

theorem convolution_patch_change (a b : ℤ → ℚ) (t : ℕ) (k : ℤ) (u v : ℚ) :
    convolution a (patch b u) t k = convolution a (patch b v) t k + (u-v)*a k := by
  unfold convolution
  rw [Finset.sum_range_succ',Finset.sum_range_succ']
  have he (j : ℕ) : (j : ℤ)+1 ≠ 0 := by omega
  simp only [Nat.cast_add,Nat.cast_one,he,patch,ite_false,Nat.cast_zero,ite_true,sub_zero]
  ring

theorem variable_convolution_adjacent {a b : ℤ → ℚ} (ha : LogConcave a) (hb : LogConcave b)
    (hzero : b 0 = 1) (hl : ∀ i < 0, b i = 0)
    (t : ℕ) (hpos : b ((t:ℤ)+1) = 0)
    (β : ℤ → ℚ) (L : ℤ) (haL : ∀ i < L, a i = 0)
    (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ 1)
    (hmon : ∀ i, L ≤ i → β i ≤ β (i+1))
    (hconc : ∀ i, L ≤ i-1 → β (i+1)-β i ≤ β i-β (i-1)) (k : ℤ) :
    convolution a (patch b (β (k-1))) t (k-1)*convolution a (patch b (β (k+1))) t (k+1)
      ≤ (convolution a (patch b (β k)) t k)^2 := by
  by_cases hk : L ≤ k-1
  · let U := patch b (β k)
    have hU : LogConcave U := patch_logconcave hb hzero hl (hβ k).1 (hβ k).2
    have hcl := convolution_adjacent ha hU t
      (by simp [U,patch,hl (-1) (by decide)])
      (by
        have ht : (t:ℤ)+1 ≠ 0 := by omega
        simp [U,patch,ht,hpos]) k
    have hcr := convolution_cross ha hU.nonneg t k
    have hcn (i : ℤ) : 0 ≤ convolution a U t i :=
      Finset.sum_nonneg (fun _ _ => mul_nonneg (ha.nonneg _) (hU.nonneg _))
    rw [convolution_patch_change a b t (k-1) (β (k-1)) (β k),
      convolution_patch_change a b t (k+1) (β (k+1)) (β k)]
    have hEq (v w z : ℚ) : v+(w-z)*a (k-1) = v-(z-w)*a (k-1) := by ring
    rw [hEq]
    exact variable_diagonal (ha.nonneg _) (ha.nonneg _) (hcn _) (sub_nonneg.mpr (hmon k (by omega)))
      (hconc k hk) hcr (by simpa [pow_two] using hcl)
  · have hz : convolution a (patch b (β (k-1))) t (k-1) = 0 := by
      unfold convolution
      apply Finset.sum_eq_zero
      intro j _
      rw [haL _ (by omega),zero_mul]
    rw [hz,zero_mul]
    exact sq_nonneg _

#print axioms variable_convolution_adjacent


/-- The zero-extended binomial row (vary the lower index). -/
def chooseRow (t : ℕ) (j : ℤ) : ℚ := if j < 0 then 0 else (t.choose j.toNat : ℚ)

/-- The zero-extended binomial column (vary the upper index). -/
def chooseCol (t : ℕ) (j : ℤ) : ℚ := if j < 0 then 0 else (j.toNat.choose t : ℚ)

theorem chooseRow_pos {t : ℕ} {j : ℤ} : 0 < chooseRow t j ↔ 0 ≤ j ∧ j ≤ t := by
  by_cases h : j < 0
  · simp [chooseRow,h,show ¬ 0 ≤ j by omega]
  · rw [chooseRow,ite_eq_right h,Nat.cast_pos]
    refine ⟨fun hp => ⟨by omega,?_⟩,fun hp => Nat.choose_pos (by omega)⟩
    by_contra! hn
    rw [Nat.choose_eq_zero_of_lt (show t < j.toNat by omega)] at hp
    exact Nat.lt_irrefl _ hp

theorem chooseCol_pos {t : ℕ} {j : ℤ} : 0 < chooseCol t j ↔ (t:ℤ) ≤ j := by
  by_cases h : j < 0
  · simp [chooseCol,h,show ¬ (t:ℤ) ≤ j by omega]
  · rw [chooseCol,ite_eq_right h,Nat.cast_pos]
    refine ⟨fun hp => ?_,fun hp => Nat.choose_pos (by omega)⟩
    by_contra! hn
    rw [Nat.choose_eq_zero_of_lt (show j.toNat < t by omega)] at hp
    exact Nat.lt_irrefl _ hp

theorem choose_row_nat_lc {t j : ℕ} (hj : j+1 ≤ t) :
    (t.choose j : ℚ)*(t.choose (j+2) : ℚ) ≤ (t.choose (j+1) : ℚ)^2 := by
  have h1 := Nat.choose_succ_right_eq t j
  have h2 := Nat.choose_succ_right_eq t (j+1)
  have h1q : (t.choose (j+1) : ℚ)*((j:ℚ)+1) = (t.choose j : ℚ)*((t:ℚ)-j) := by
    have he : ((t.choose (j+1)*(j+1) : ℕ) : ℚ) =
        ((t.choose j*(t-j) : ℕ) : ℚ) := by exact_mod_cast h1
    push_cast [Nat.cast_sub (show j ≤ t by omega)] at he
    exact he
  have h2q : (t.choose (j+2) : ℚ)*((j:ℚ)+2) = (t.choose (j+1) : ℚ)*((t:ℚ)-(j+1)) := by
    have he : ((t.choose (j+2)*((j+1)+1) : ℕ) : ℚ) =
              ((t.choose (j+1)*(t-(j+1)) : ℕ) : ℚ) := by exact_mod_cast h2
    push_cast [Nat.cast_sub hj] at he
    linarith only [he]
  have hpos : 0 < ((j:ℚ)+2)*((t:ℚ)-j) := by
    apply mul_pos (by positivity)
    exact sub_pos.mpr (by exact_mod_cast (show j < t by omega))
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = ((t.choose j : ℚ)*((t:ℚ)-j))*((t.choose (j+2):ℚ)*((j:ℚ)+2)) := by ring
    _ = ((t.choose (j+1):ℚ)^2)*(((j:ℚ)+1)*((t:ℚ)-(j+1))) := by rw [← h1q,h2q]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

theorem choose_col_nat_lc {t j : ℕ} (hj : t ≤ j) :
    (j.choose t : ℚ)*((j+2).choose t : ℚ) ≤ ((j+1).choose t : ℚ)^2 := by
  have cast_eq (n : ℕ) (h : t ≤ n+1) :
      (n.choose t : ℚ)*((n:ℚ)+1) = ((n+1).choose t : ℚ)*((n:ℚ)+1-t) := by
    have he : ((n.choose t*(n+1) : ℕ) : ℚ) = (((n+1).choose t*(n+1-t) : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_mul_succ_eq n t
    push_cast [Nat.cast_sub h] at he
    exact he
  have h1 := cast_eq j (by omega)
  have h2 := cast_eq (j+1) (by omega)
  push_cast at h2
  have hpos : 0 < ((j:ℚ)+1)*((j:ℚ)+1+1-t) := by
    have hb : (t:ℚ) ≤ j := by exact_mod_cast hj
    exact mul_pos (by positivity) (by linarith)
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = ((j.choose t : ℚ)*((j:ℚ)+1))*(((j+2).choose t : ℚ)*((j:ℚ)+1+1-t)) := by ring
    _ = ((j+1).choose t : ℚ)^2*(((j:ℚ)+1-t)*((j:ℚ)+1+1)) := by rw [h1,← h2]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith

theorem chooseRow_lc (t : ℕ) : LogConcave (chooseRow t) := by
  have nonneg (i : ℤ) : 0 ≤ chooseRow t i := by unfold chooseRow; split <;> positivity
  refine ⟨nonneg,?_,?_⟩
  · intro i j k hij hjk hi hk
    have h1 := chooseRow_pos.mp hi
    have h2 := chooseRow_pos.mp hk
    exact chooseRow_pos.mpr ⟨by omega,by omega⟩
  · intro i
    by_cases h : 0 ≤ i-1 ∧ i+1 ≤ t
    · have hi : i-1 = ((i-1).toNat : ℤ) := by omega
      have hmid : i = (((i-1).toNat+1 : ℕ) : ℤ) := by omega
      have hh : i+1 = (((i-1).toNat+2 : ℕ) : ℤ) := by omega
      have e (j : ℤ) (b : ℕ) (he : j = b) : chooseRow t j = t.choose b := by
        rw [he]; simp [chooseRow]
      rw [e _ _ hi,e _ _ hh,e _ _ hmid]
      simpa [pow_two] using (choose_row_nat_lc (t:=t) (j:=(i-1).toNat) (by omega))
    · have hz : chooseRow t (i-1)=0 ∨ chooseRow t (i+1)=0 := by
        by_cases hh : 0 ≤ i-1
        · exact Or.inr (le_antisymm (le_of_not_gt (fun hp => h ⟨hh,(chooseRow_pos.mp hp).2⟩)) (nonneg _))
        · exact Or.inl (le_antisymm (le_of_not_gt (fun hp => hh (chooseRow_pos.mp hp).1)) (nonneg _))
      rcases hz with e | e
      · rw [e,zero_mul]; exact mul_nonneg (nonneg _) (nonneg _)
      · rw [e,mul_zero]; exact mul_nonneg (nonneg _) (nonneg _)

theorem chooseCol_lc (t : ℕ) : LogConcave (chooseCol t) := by
  have nonneg (i : ℤ) : 0 ≤ chooseCol t i := by unfold chooseCol; split <;> positivity
  refine ⟨nonneg,?_,?_⟩
  · intro i j k hij _ hi _
    exact chooseCol_pos.mpr ((chooseCol_pos.mp hi).trans hij)
  · intro i
    by_cases h : (t:ℤ) ≤ i-1
    · have hi : i-1 = ((i-1).toNat : ℤ) := by omega
      have hmid : i = (((i-1).toNat+1 : ℕ) : ℤ) := by omega
      have hh : i+1 = (((i-1).toNat+2 : ℕ) : ℤ) := by omega
      have e (j : ℤ) (b : ℕ) (he : j = b) : chooseCol t j = b.choose t := by
        rw [he]; simp [chooseCol]
      rw [e _ _ hi,e _ _ hh,e _ _ hmid]
      simpa [pow_two] using (choose_col_nat_lc (t:=t) (j:=(i-1).toNat) (by omega))
    · have hz : chooseCol t (i-1)=0 :=
        le_antisymm (le_of_not_gt (fun hp => h (chooseCol_pos.mp hp))) (nonneg _)
      rw [hz,zero_mul]; exact mul_nonneg (nonneg _) (nonneg _)

#print axioms chooseRow_lc
#print axioms chooseCol_lc


theorem chooseCol_mono (t : ℕ) : Monotone (chooseCol t) := by
  intro i j hij
  by_cases h : i < 0
  · rw [chooseCol,ite_eq_left h]
    exact (chooseCol_lc t).nonneg _
  · rw [chooseCol,ite_eq_right h,chooseCol,ite_eq_right (by omega)]
    exact_mod_cast Nat.choose_le_choose t (show i.toNat ≤ j.toNat by omega)

theorem reciprocal_convex {a b c : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a*c ≤ b*b) : 2/b ≤ 1/a + 1/c := by
  have hrec : (1/b)*(1/b) ≤ (1/a)*(1/c) := by
    field_simp
    nlinarith only [h]
  have he : 2/b = 2*(1/b) := by ring
  rw [he]
  have hpos : 0 < 1/a+1/c+2*(1/b) := by positivity
  generalize 1/a = x at *
  generalize 1/b = y at *
  generalize 1/c = z at *
  apply le_of_mul_le_mul_right _ hpos
  nlinarith only [hrec,sq_nonneg (x-z)]

def diagCoeff (t d : ℕ) (i : ℤ) : ℚ := max 0 (1-(d:ℚ)/chooseCol t i)

theorem diagCoeff_bounds (t d : ℕ) (i : ℤ) : 0 ≤ diagCoeff t d i ∧ diagCoeff t d i ≤ 1 := by
  refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
  exact sub_le_self _ (div_nonneg (by positivity) ((chooseCol_lc t).nonneg i))

theorem diagCoeff_eq {t d : ℕ} {i : ℤ} (h : (d:ℚ) ≤ chooseCol t i)
    (hi : 0 < chooseCol t i) :
    diagCoeff t d i = 1-(d:ℚ)/chooseCol t i := by
  apply max_eq_right
  apply sub_nonneg.mpr
  exact (div_le_iff₀ hi).mpr (by simpa using h)

theorem diagCoeff_mono_on {t d : ℕ} {L : ℤ} (hL : (t:ℤ) ≤ L)
    (hd : (d:ℚ) ≤ chooseCol t L) (i : ℤ) (hi : L ≤ i) :
    diagCoeff t d i ≤ diagCoeff t d (i+1) := by
  have h1 := chooseCol_mono t hi
  have h2 := chooseCol_mono t (show i ≤ i+1 by omega)
  have p1 : 0 < chooseCol t i := chooseCol_pos.mpr (by omega)
  have p2 := p1.trans_le h2
  rw [diagCoeff_eq (hd.trans h1) p1,diagCoeff_eq (hd.trans (h1.trans h2)) p2]
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) p1 h2) _

theorem diagCoeff_concave_on {t d : ℕ} {L : ℤ} (hL : (t:ℤ) ≤ L)
    (hd : (d:ℚ) ≤ chooseCol t L) (i : ℤ) (hi : L ≤ i-1) :
    diagCoeff t d (i+1)-diagCoeff t d i ≤ diagCoeff t d i-diagCoeff t d (i-1) := by
  have a : 0 < chooseCol t (i-1) := chooseCol_pos.mpr (by omega)
  have b : 0 < chooseCol t i := chooseCol_pos.mpr (by omega)
  have c : 0 < chooseCol t (i+1) := chooseCol_pos.mpr (by omega)
  have h₁ := diagCoeff_eq (hd.trans (chooseCol_mono t hi)) a
  have h₂ := diagCoeff_eq (hd.trans (chooseCol_mono t (show L ≤ i by omega))) b
  have h₃ := diagCoeff_eq (hd.trans (chooseCol_mono t (show L ≤ i+1 by omega))) c
  rw [h₁,h₂,h₃]
  have h := mul_le_mul_of_nonneg_left
    (reciprocal_convex a b c ((chooseCol_lc t).adjacent i)) (show (0:ℚ) ≤ d by positivity)
  simp only [mul_add] at h
  have hh (x : ℚ) : (d:ℚ)*(1/x) = (d:ℚ)/x := by rw [mul_one_div]
  rw [hh,hh] at h
  rw [show (d:ℚ)*(2/chooseCol t i) = 2*((d:ℚ)/chooseCol t i) by ring] at h
  linarith only [h]

#print axioms diagCoeff_concave_on


/-- The product-basis coefficient for adding one edge and introducing s
new vertices. Its Vandermonde form is convenient for the counting bridge. -/
theorem choose_product_term (n k t s : ℕ) (hs : s ≤ t) :
    n.choose (k+s) * (k+s).choose t * t.choose s =
      n.choose k * k.choose (t-s) * (n-k).choose s := by
  have h1 := Nat.choose_mul (n := n) (k := k+s) (s := k) (by omega)
  have hn : k+s-k = s := by omega
  rw [hn] at h1
  have h2 := Nat.choose_mul (n := k+s) (k := t) (s := s) hs
  have hm : k+s-s = k := by omega
  rw [hm, ← Nat.choose_symm_add (a:=k) (b:=s)] at h2
  calc
    _ = n.choose (k+s) * ((k+s).choose t * t.choose s) := by ring
    _ = (n.choose (k+s) * (k+s).choose k) * k.choose (t-s) := by rw [h2]; ring
    _ = _ := by rw [h1]; ring

theorem choose_product_expansion (n k t : ℕ) :
    n.choose k * n.choose t =
      ∑ s ∈ Finset.range (t+1), n.choose (k+s) * (k+s).choose t * t.choose s := by
  by_cases hk : k ≤ n
  · have hV := Nat.add_choose_eq (n-k) k t
    rw [Nat.sub_add_cancel hk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hV
    rw [hV,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [choose_product_term n k t s (by have := Finset.mem_range.mp hs; omega)]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k),zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro s _
    rw [Nat.choose_eq_zero_of_lt (by omega : n < k+s),zero_mul,zero_mul]

#print axioms choose_product_expansion


def chooseEval (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n+1), (n.choose k : ℚ)*f k

/-- Uniqueness of the coefficients does not require representing the infinite
sequence as a polynomial: evaluation at natural inputs is triangular. -/
theorem chooseEval_injective : Function.Injective chooseEval := by
  intro f g h
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := congrFun h n
    unfold chooseEval at he
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul,one_mul] at he
    have hs : (∑ k ∈ Finset.range n, (n.choose k : ℚ)*f k) =
        ∑ k ∈ Finset.range n, (n.choose k : ℚ)*g k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [ih k (Finset.mem_range.mp hk)]
    rw [hs] at he
    exact add_left_cancel he

#print axioms chooseEval_injective

/-- The diagonal product convolution before subtracting the already present
edges. Extending by zero below the index makes the lower boundary explicit. -/
def addEdge (t : ℕ) (f : ℕ → ℚ) (k : ℕ) : ℚ :=
  (k.choose t : ℚ) * ∑ s ∈ Finset.range (t+1),
    (t.choose s : ℚ) * (if s ≤ k then f (k-s) else 0)

theorem shift_choose_sum (n s : ℕ) (f : ℕ → ℚ) :
    (∑ k ∈ Finset.range (n+1), if s ≤ k then (n.choose k : ℚ) * f (k-s) else 0) =
      ∑ j ∈ Finset.range (n+1), (n.choose (j+s) : ℚ) * f j := by
  classical
  rw [← Finset.sum_filter]
  have hz : (∑ j ∈ (Finset.range (n+1)).filter (fun j => j+s ≤ n),
        (n.choose (j+s) : ℚ) * f j) =
      ∑ j ∈ Finset.range (n+1), (n.choose (j+s) : ℚ) * f j := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hmem hout
    have hn : n < j+s := by
      by_contra! h
      exact hout (Finset.mem_filter.mpr ⟨hmem,h⟩)
    rw [Nat.choose_eq_zero_of_lt hn,Nat.cast_zero,zero_mul]
  rw [← hz]
  apply Finset.sum_bij (fun k _ => k-s)
  · intro k hk
    simp only [Finset.mem_filter,Finset.mem_range] at hk ⊢
    omega
  · intro i hi j hj he
    simp only [Finset.mem_filter,Finset.mem_range] at hi hj
    omega
  · intro j hj
    simp only [Finset.mem_filter,Finset.mem_range] at hj ⊢
    refine ⟨j+s,⟨by omega,by omega⟩,by omega⟩
  · intro k hk
    have h : s ≤ k := (Finset.mem_filter.mp hk).2
    rw [Nat.sub_add_cancel h]

#print axioms shift_choose_sum


theorem chooseEval_addEdge (t : ℕ) (f : ℕ → ℚ) (n : ℕ) :
    chooseEval (addEdge t f) n = (n.choose t : ℚ)*chooseEval f n := by
  classical
  unfold chooseEval addEdge
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range (n+1))]
  calc
    _ = ∑ s ∈ Finset.range (t+1),
        ∑ k ∈ Finset.range (n+1), if s ≤ k then
          (n.choose k : ℚ) * (((k-s+s).choose t : ℚ) * (t.choose s : ℚ) * f (k-s)) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro k _
      split <;> rename_i h
      · rw [Nat.sub_add_cancel h]
        ring
      · simp
    _ = ∑ s ∈ Finset.range (t+1),
        ∑ j ∈ Finset.range (n+1),
          (n.choose (j+s) : ℚ) * (((j+s).choose t : ℚ) * (t.choose s : ℚ) * f j) := by
      exact Finset.sum_congr rfl (fun s _ =>
        shift_choose_sum n s (fun j => (((j+s).choose t : ℚ) * (t.choose s : ℚ) * f j)))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have h := congrArg (fun z : ℕ => (z : ℚ)) (choose_product_expansion n j t)
      push_cast at h
      simp only [← mul_assoc,← Finset.sum_mul]
      rw [← h]
      ring

#print axioms chooseEval_addEdge


def nestedCoeff (t : ℕ) : ℕ → ℕ → ℚ
  | 0, k => if k=0 then 1 else 0
  | d+1, k => (addEdge t (nestedCoeff t d) k - (d:ℚ)*nestedCoeff t d k) / ((d:ℚ)+1)

private theorem choose_eval_step (t d n : ℕ) (f : ℕ → ℚ) :
    chooseEval (fun k => (addEdge t f k - (d:ℚ)*f k) / ((d:ℚ)+1)) n =
      (((n.choose t : ℚ)-(d:ℚ))*chooseEval f n)/((d:ℚ)+1) := by
  have h := chooseEval_addEdge t f n
  unfold chooseEval at h ⊢
  simp_rw [← mul_div_assoc]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  simp_rw [mul_sub, mul_left_comm _ (d:ℚ)]
  rw [Finset.sum_sub_distrib, h, ← Finset.mul_sum, sub_mul]
  ring

private theorem choose_next_rat (q d : ℕ) :
    (q.choose (d+1):ℚ) = (((q:ℚ)-(d:ℚ))*(q.choose d : ℚ))/((d:ℚ)+1) := by
  by_cases h : d ≤ q
  · apply (eq_div_iff (by positivity)).mpr
    have e : ((q.choose (d+1)*(d+1) : ℕ) : ℚ) =
      ((q.choose d*(q-d) : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_succ_right_eq q d
    push_cast [Nat.cast_sub h] at e
    simpa [mul_comm] using e
  · rw [Nat.choose_eq_zero_of_lt (by omega : q < d+1),Nat.choose_eq_zero_of_lt (by omega : q < d)]
    simp

theorem nestedCoeff_evaluates (t d n : ℕ) :
    chooseEval (nestedCoeff t d) n = ((n.choose t).choose d : ℚ) := by
  induction d with
  | zero =>
    unfold chooseEval
    rw [Finset.sum_eq_single 0]
    · simp [nestedCoeff]
    · intro k _ h
      simp [nestedCoeff,h]
    · simp
  | succ d ih =>
    rw [show nestedCoeff t (d+1) = fun k =>
      (addEdge t (nestedCoeff t d) k - (d:ℚ)*nestedCoeff t d k) / ((d:ℚ)+1) from rfl]
    rw [choose_eval_step,ih,choose_next_rat]

#print axioms nestedCoeff_evaluates


theorem value_dominated_by_eval {f : ℕ → ℚ} (hf : ∀ i, 0 ≤ f i) (k : ℕ) :
    f k ≤ chooseEval f k := by
  unfold chooseEval
  rw [Finset.sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul]
  have h : 0 ≤ ∑ j ∈ Finset.range k, (k.choose j : ℚ)*f j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hf j)
  linarith

theorem positive_nestedCoeff_uses_available_edges {t d k : ℕ}
    (hf : ∀ j, 0 ≤ nestedCoeff t d j) (h : 0 < nestedCoeff t d k) :
    d ≤ k.choose t := by
  have he := h.trans_le (value_dominated_by_eval hf k)
  rw [nestedCoeff_evaluates] at he
  by_contra! hbad
  rw [Nat.choose_eq_zero_of_lt hbad,Nat.cast_zero] at he
  exact lt_irrefl _ he

theorem nestedCoeff_nonneg (t d k : ℕ) : 0 ≤ nestedCoeff t d k := by
  induction d generalizing k with
  | zero => simp [nestedCoeff]; split <;> norm_num
  | succ d ih =>
    rw [nestedCoeff]
    apply div_nonneg _ (by positivity)
    have hsum : nestedCoeff t d k ≤ ∑ s ∈ Finset.range (t+1),
        (t.choose s : ℚ) * (if s ≤ k then nestedCoeff t d (k-s) else 0) := by
      have h := Finset.single_le_sum (f := fun s : ℕ =>
          (t.choose s : ℚ) * (if s ≤ k then nestedCoeff t d (k-s) else 0))
        (fun s _ => mul_nonneg (by positivity) (by split <;> first | exact ih _ | norm_num))
        (show 0 ∈ Finset.range (t+1) by simp)
      simpa using h
    apply sub_nonneg.mpr
    by_cases h : 0 < nestedCoeff t d k
    · have hcap : (d:ℚ) ≤ (k.choose t : ℚ) :=
        by exact_mod_cast positive_nestedCoeff_uses_available_edges ih h
      exact (mul_le_mul_of_nonneg_right hcap (ih k)).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    · have hz := le_antisymm (le_of_not_gt h) (ih k)
      rw [hz,mul_zero]
      exact mul_nonneg (by positivity) (by simpa [hz] using hsum)

#print axioms nestedCoeff_nonneg

end KiwiLean.Wave59_2
