import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! The two rational caps of Wave 3.7 have numerator a=1 or a=pU−1.
At dilation k+p, translation upward by a preserves the scaled distance
a*k−p*y below the apex. A fixed number of bottom slices remains.
Their weighted count is polynomial in k, giving the periodic contribution
for arbitrary wedge dimension without a cone generating-function formula. -/
namespace KiwiLean.Wave3_7
open Finset
/-- n base coordinates and one height, after dilation of the rational cap. -/
abbrev Cap (n a p U k : ℕ) := {w : (Fin n → ℕ) × ℕ //
  a * (∑ i, w.1 i) + (p*U) * w.2 ≤ a*U*k}

abbrev Bottom (n a p U k : ℕ) := {w : Cap n a p U (k+p) // w.val.2 < a}

private theorem translated (n a p U k : ℕ) (x : Fin n → ℕ) (y : ℕ) :
    a*(∑ i, x i)+(p*U)*(y+a) ≤ a*U*(k+p) ↔
      a*(∑ i, x i)+(p*U)*y ≤ a*U*k := by
  rw [Nat.mul_add,Nat.mul_add,← Nat.add_assoc,show p*U*a = a*U*p by ring]
  omega

/-- All lattice points at k+p split into bottom slices and a translated copy
of the lattice points at k. The equivalence applies to the actual inequalities. -/
def capStep (n a p U k : ℕ) : Bottom n a p U k ⊕ Cap n a p U k ≃ Cap n a p U (k+p) where
  toFun
    | .inl w => w.val
    | .inr w => ⟨(w.val.1,w.val.2+a),(translated ..).mpr w.property⟩
  invFun w := if h : w.val.2 < a then .inl ⟨w,h⟩ else
    .inr ⟨(w.val.1,w.val.2-a),(translated ..).mp (by
      rw [Nat.sub_add_cancel (by omega : a ≤ w.val.2)]; exact w.property)⟩
  left_inv := by
    rintro (w|w)
    · simp [w.property]
    · simp
  right_inv w := by
    by_cases h : w.val.2 < a
    · simp [h]
    · simp [h,Nat.sub_add_cancel (Nat.le_of_not_gt h)]

open Polynomial
noncomputable section

abbrev Simplex (n t : ℕ) := {x : Fin n → ℕ // ∑ i, x i ≤ t}

private def addSlack (n t : ℕ) : Simplex n t ≃ {x : Fin (n+1) → ℕ // ∑ i, x i = t} where
  toFun x := ⟨Fin.cons (t-∑ i, x.val i) x.val,by simp [Fin.sum_univ_succ,Nat.sub_add_cancel x.property]⟩
  invFun x := ⟨fun i => x.val i.succ,by change ∑ i : Fin n, x.val i.succ ≤ t; have := x.property; rw [Fin.sum_univ_succ] at this; omega⟩
  left_inv x := by apply Subtype.ext; funext i; simp
  right_inv x := by
    apply Subtype.ext; funext i; refine Fin.cases ?_ (fun _ => by simp) i
    simp only [Fin.cons_zero]
    have := x.property; rw [Fin.sum_univ_succ] at this; omega

private def simplexEquiv (n t : ℕ) := (addSlack n t).trans (Sym.equivNatSumOfFintype (Fin (n+1)) t).symm
instance (n t : ℕ) : Fintype (Simplex n t) := Fintype.ofEquiv _ (simplexEquiv n t).symm

theorem simplex_count (n t : ℕ) : Fintype.card (Simplex n t) = (t+n).choose n := by
  rw [Fintype.card_congr (simplexEquiv n t),Sym.card_sym_eq_choose,Fintype.card_fin]
  rw [show n+1+t-1=t+n by omega,Nat.choose_symm_of_eq_add (n := t+n) (by omega : t+n=t+n)]

private def offset (a p U : ℕ) (y : Fin a) := (p*U*(a-y.val))/a

private theorem bottom_bound {a : ℕ} (p U k s : ℕ) (y : Fin a) :
    a*s+p*U*y.val ≤ a*U*(k+p) ↔ s ≤ U*k+offset a p U y := by
  have ha : 0 < a := by have := y.isLt; omega
  have split : p*U*(a-y.val)+p*U*y.val = a*U*p := by
    rw [← Nat.mul_add,Nat.sub_add_cancel y.isLt.le]; ring
  have eq : U*k+offset a p U y = (U*k*a+p*U*(a-y.val))/a := by
    unfold offset; rw [Nat.add_comm (U*k*a),Nat.add_mul_div_right _ _ ha,add_comm]
  rw [eq,Nat.le_div_iff_mul_le ha,Nat.mul_add,show U*k*a=a*U*k by ring,mul_comm s a]
  omega

private def bottomSlices (n a p U k : ℕ) :
    Bottom n a p U k ≃ (Σ y : Fin a, Simplex n (U*k+offset a p U y)) where
  toFun w := ⟨⟨w.val.val.2,w.property⟩,w.val.val.1,(bottom_bound ..).mp w.val.property⟩
  invFun w := ⟨⟨(w.2.val,w.1.val),(bottom_bound ..).mpr w.2.property⟩,w.1.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The extra lattice points are counted by the bottom a simplex slices. -/
theorem bottom_count (n a p U k : ℕ) :
    Nat.card (Bottom n a p U k) =
      ∑ y : Fin a, (U*k + p*U*(a-y.val)/a + n).choose n := by
  rw [Nat.card_congr (bottomSlices n a p U k),Nat.card_eq_fintype_card,Fintype.card_sigma]
  exact sum_congr rfl fun y _ => simplex_count n (U*k+offset a p U y)

/-- Finiteness of the actual lattice points for all positive parameters. -/
private theorem capFinite (n a p U k : ℕ) (ha : 0 < a) (hp : 0 < p) (hU : 0 < U) :
    Finite (Cap n a p U k) := by
  let bound := a*U*k
  have bx (w : Cap n a p U k) (i) : w.val.1 i ≤ bound := calc
    _ ≤ ∑ j, w.val.1 j := single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)
    _ ≤ a*(∑ j, w.val.1 j) := Nat.le_mul_of_pos_left _ ha
    _ ≤ _ := (Nat.le_add_right _ _).trans w.property
  have by' (w : Cap n a p U k) : w.val.2 ≤ bound := calc
    _ ≤ p*U*w.val.2 := Nat.le_mul_of_pos_left _ (Nat.mul_pos hp hU)
    _ ≤ _ := (Nat.le_add_left _ _).trans w.property
  let f (w : Cap n a p U k) : (Fin n → Fin (bound+1)) × Fin (bound+1) :=
    (fun i => ⟨_,Nat.lt_succ_of_le (bx w i)⟩,⟨_,Nat.lt_succ_of_le (by' w)⟩)
  exact Finite.of_injective f fun x y he => Subtype.ext (Prod.ext
    (funext fun i => congrArg (fun z => ((z.1 i : Fin (bound+1)).val)) he)
    (congrArg (fun z => (z.2 : Fin (bound+1)).val) he))

variable {n a p U : ℕ}
private def z (a p k y : ℕ) : ℚ := a*k - (p:ℚ)*y
private theorem z_shift (a p k y : ℕ) : z a p (k+p) (y+a) = z a p k y := by
  simp [z]; ring

/-- Sum of a polynomial in the centered height over all cap lattice points. -/
def moment (n a p U : ℕ) (ha : 0<a) (hp : 0<p) (hU : 0<U) (V : ℚ[X]) (k : ℕ) : ℚ := by
  letI := capFinite n a p U k ha hp hU
  letI := Fintype.ofFinite (Cap n a p U k)
  exact ∑ w : Cap n a p U k, V.eval (z a p k w.val.2)

private def bottomPoly (n a p U : ℕ) (V : ℚ[X]) : ℚ[X] :=
  ∑ y : Fin a, (preHilbertPoly ℚ n 0).comp (C (U:ℚ)*X+C (offset a p U y : ℚ)) *
    V.comp (C (a:ℚ)*(X+C (p:ℚ))-C ((p:ℚ)*y.val))

theorem moment_step (ha : 0<a) (hp : 0<p) (hU : 0<U) (V : ℚ[X]) (k : ℕ) :
    moment n a p U ha hp hU V (k+p) = moment n a p U ha hp hU V k + (bottomPoly n a p U V).eval (k:ℚ) := by
  classical
  let := capFinite n a p U k ha hp hU
  let := capFinite n a p U (k+p) ha hp hU
  let := Fintype.ofFinite (Cap n a p U k)
  let := Fintype.ofFinite (Cap n a p U (k+p))
  let := Fintype.ofEquiv _ (bottomSlices n a p U k).symm
  unfold moment
  rw [← Equiv.sum_comp (capStep n a p U k) (fun w => V.eval (z a p (k+p) w.val.2)),Fintype.sum_sum_type]
  change (∑ w : Bottom n a p U k, V.eval (z a p (k+p) w.val.val.2)) +
    (∑ w : Cap n a p U k, V.eval (z a p (k+p) (w.val.2+a))) = _
  simp only [z_shift]
  rw [add_comm]
  congr 1
  rw [← Equiv.sum_comp (bottomSlices n a p U k).symm (fun w => V.eval (z a p (k+p) w.val.val.2)),Fintype.sum_sigma]
  unfold bottomPoly
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro y _
  change (∑ _ : Simplex n (U*k+offset a p U y), V.eval (z a p (k+p) y.val)) = _
  simp only [sum_const,card_univ,nsmul_eq_mul,simplex_count,
    eval_mul,eval_comp,eval_add,eval_X,eval_C,eval_sub]
  rw [← Nat.cast_mul,← Nat.cast_add,preHilbertPoly_eq_choose_add_sub ℚ n (Nat.zero_le _)]
  simp [z]

/-- Every rational polynomial has a rational polynomial antidifference with
any nonzero rational step. -/
theorem antidifference (s : ℚ) (hs : s ≠ 0) (V : ℚ[X]) :
    ∃ Q : ℚ[X], ∀ x : ℚ, Q.eval (x+s) - Q.eval x = V.eval x := by
  induction V using Polynomial.induction_on' with
  | add A B hA hB =>
    obtain ⟨Q,hQ⟩ := hA
    obtain ⟨R,hR⟩ := hB
    exact ⟨Q+R,fun x => by simp only [eval_add]; linarith [hQ x,hR x]⟩
  | monomial j c =>
    let b := c*s^j/(j+1 : ℚ)
    refine ⟨C b * (Polynomial.bernoulli (j+1)).comp (X*C s⁻¹), fun x => ?_⟩
    simp only [eval_mul,eval_C,eval_comp,eval_X,eval_monomial]
    rw [show (x+s)*s⁻¹ = 1+x*s⁻¹ by field_simp; ring,bernoulli_eval_one_add]
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    dsimp [b]
    rw [mul_pow,inv_pow]
    field_simp
    ring

/-- All centered cap moments are an ordinary polynomial plus a periodic
constant term. No residue-dependent positive degrees occur. -/
theorem moment_split (ha : 0<a) (hp : 0<p) (hU : 0<U) (V : ℚ[X]) :
    ∃ Q : ℚ[X], ∃ r : ℕ → ℚ, (∀ k, r (k+p) = r k) ∧
      ∀ k, moment n a p U ha hp hU V k = Q.eval (k:ℚ) + r k := by
  obtain ⟨Q,hQ⟩ := antidifference p (by exact_mod_cast hp.ne') (bottomPoly n a p U V)
  refine ⟨Q,fun k => moment n a p U ha hp hU V k-Q.eval (k:ℚ),?_,fun _ => by ring⟩
  intro k
  dsimp only
  rw [moment_step,Nat.cast_add]
  linarith [hQ k]

/-- A factor (c,b) represents the fiber weight c*k+1+b*z, where
z=a*k-p*y is the scaled distance from the rational apex. -/
def weighted (n a p U : ℕ) (ha : 0<a) (hp : 0<p) (hU : 0<U) (V : ℚ[X])
    (L : List (ℚ × ℚ)) (k : ℕ) : ℚ := by
  letI := capFinite n a p U k ha hp hU
  letI := Fintype.ofFinite (Cap n a p U k)
  exact ∑ w : Cap n a p U k, V.eval (z a p k w.val.2) *
    (L.map fun t => t.1*k+1+t.2*z a p k w.val.2).prod

private theorem weighted_cons (ha : 0<a) (hp : 0<p) (hU : 0<U) (V : ℚ[X])
    (t : ℚ × ℚ) (L : List (ℚ × ℚ)) (k : ℕ) :
    weighted n a p U ha hp hU V (t::L) k =
      (t.1*k+1)*weighted n a p U ha hp hU V L k +
        weighted n a p U ha hp hU (C t.2 * X * V) L k := by
  unfold weighted
  simp only [List.map_cons,List.prod_cons,mul_sum,← sum_add_distrib,eval_mul,eval_C,eval_X]
  apply sum_congr rfl
  intro w _
  ring

/-- A polynomial residue correction of degree at most the number of fibers.
For a specified splitting of the base moment, this constructs a compatible
splitting whose top coefficient is the product of the fiber slopes times
that same base residue. -/
theorem weighted_split (ha : 0<a) (hp : 0<p) (hU : 0<U) (L : List (ℚ × ℚ))
    (V Q : ℚ[X]) (r : ℕ → ℚ) (hr : ∀ k, r (k+p)=r k)
    (base : ∀ k, moment n a p U ha hp hU V k = Q.eval (k:ℚ)+r k) :
    ∃ S : ℚ[X], ∃ E : ℕ → ℚ[X], (∀ k, E (k+p)=E k) ∧
      (∀ k j, L.length < j → (E k).coeff j = 0) ∧
      (∀ k, (E k).coeff L.length = (L.map Prod.fst).prod * r k) ∧
      ∀ k, weighted n a p U ha hp hU V L k = S.eval (k:ℚ)+(E k).eval (k:ℚ) := by
  induction L generalizing V Q r with
  | nil =>
    refine ⟨Q,fun k => C (r k),fun k => congrArg C (hr k),?_,by simp,?_⟩
    · intro k j hj; simp [coeff_C,show j ≠ 0 by simpa using hj.ne']
    · intro k; simpa [weighted,moment] using base k
  | cons t L ih =>
    obtain ⟨S,E,ep,ez,ec,ew⟩ := ih V Q r hr base
    obtain ⟨Q',r',hp',base'⟩ := moment_split (n := n) ha hp hU (C t.2 * X * V)
    obtain ⟨T,F,fp,fz,_,fw⟩ := ih _ Q' r' hp' base'
    let lift (A B : ℚ[X]) := C t.1*(A*X)+A+B
    refine ⟨lift S T,fun k => lift (E k) (F k),fun k => by dsimp only; rw [ep,fp],?_,?_,?_⟩
    · intro k j hj
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by simp at hj; omega)
      simp only [List.length_cons] at hj
      simp [lift,coeff_add,coeff_C_mul,coeff_mul_X,ez k j (by omega),
        ez k (j+1) (by omega),fz k (j+1) (by omega)]
    · intro k
      simp [lift,coeff_add,coeff_C_mul,coeff_mul_X,ez k _ (Nat.lt_succ_self _),
        fz k _ (Nat.lt_succ_self _),ec,mul_assoc]
    · intro k
      rw [weighted_cons,ew,fw]
      simp only [lift,eval_add,eval_mul,eval_C,eval_X]
      ring

/-- Integral fiber points t_i ≥ 0 satisfying
t_i ≤ (c_i+b_i*a)*k - (b_i*p)*y. The source takes each original slope
divisible by p; b_i is its quotient and c_i is the width at the apex. -/
def Wedge (n a p U k : ℕ) {i : ℕ} (c b : Fin i → ℕ) :=
  Σ w : Cap n a p U k, ∀ j, Fin ((c j + b j*a)*k - (b j*p)*w.val.2 + 1)

private def factors {i : ℕ} (c b : Fin i → ℕ) : List (ℚ × ℚ) :=
  List.ofFn fun j => ((c j : ℚ),(b j : ℚ))

theorem wedge_count (ha : 0<a) (hp : 0<p) (hU : 0<U) {i : ℕ} (c b : Fin i → ℕ) (k : ℕ) :
    (Nat.card (Wedge n a p U k c b) : ℚ) =
      weighted n a p U ha hp hU 1 (factors c b) k := by
  classical
  let := capFinite n a p U k ha hp hU
  let := Fintype.ofFinite (Cap n a p U k)
  unfold Wedge weighted
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]
  apply sum_congr rfl
  intro w _
  have bound : p*w.val.2 ≤ a*k := by
    apply Nat.le_of_mul_le_mul_right (c := U) _ hU
    calc
      p*w.val.2*U = p*U*w.val.2 := by ring
      _ ≤ a*U*k := (Nat.le_add_left _ _).trans w.property
      _ = a*k*U := by ring
  simp only [Fintype.card_pi,Fintype.card_fin,Nat.cast_prod,eval_one,one_mul,
    factors,List.map_ofFn,List.prod_ofFn]
  apply prod_congr rfl
  intro j _
  have le : b j*p*w.val.2 ≤ (c j+b j*a)*k := calc
    _ = b j*(p*w.val.2) := by ring
    _ ≤ b j*(a*k) := Nat.mul_le_mul_left _ bound
    _ ≤ _ := by rw [Nat.add_mul,← Nat.mul_assoc]; omega
  simp [z,Nat.cast_sub le]
  ring

/-- Lift a specified cap decomposition, retaining its exact periodic representative. -/
theorem wedge_given_cap (n a p U : ℕ) (ha : 0<a) (hp : 0<p) (hU : 0<U)
    (Q : ℚ[X]) (r : ℕ → ℚ) (hr : ∀ k, r (k+p)=r k)
    (hq : ∀ k, (Nat.card (Cap n a p U k) : ℚ) = Q.eval (k:ℚ)+r k)
    (i : ℕ) (c b : Fin i → ℕ) :
    ∃ S : ℚ[X], ∃ E : ℕ → ℚ[X],
      (∀ k, E (k+p)=E k) ∧ (∀ k j, i<j → (E k).coeff j=0) ∧
      (∀ k, (E k).coeff i = (∏ j, (c j : ℚ))*r k) ∧
      ∀ k, (Nat.card (Wedge n a p U k c b) : ℚ) = S.eval (k:ℚ)+(E k).eval (k:ℚ) := by
  have base (k) : moment n a p U ha hp hU 1 k = Q.eval (k:ℚ)+r k := by
    let := capFinite n a p U k ha hp hU
    let := Fintype.ofFinite (Cap n a p U k)
    simpa [moment,Nat.card_eq_fintype_card] using hq k
  obtain ⟨S,E,hep,hez,hec,hew⟩ := weighted_split ha hp hU (factors c b) 1 Q r hr base
  refine ⟨S,E,hep,by simpa [factors] using hez,by simpa [factors,List.map_ofFn,List.prod_ofFn] using hec,?_⟩
  intro k
  exact (wedge_count ha hp hU c b k).trans (hew k)

/-- For every collection of wedge fibers the nonpolynomial correction has
no terms above degree i. Its degree-i coefficient is exactly the base
cap's periodic correction multiplied by the product of the apex widths. -/
theorem wedge_periodic_coefficient (n a p U : ℕ) (ha : 0<a) (hp : 0<p) (hU : 0<U) :
    ∃ Q : ℚ[X], ∃ r : ℕ → ℚ, (∀ k, r (k+p)=r k) ∧
      (∀ k, (Nat.card (Cap n a p U k) : ℚ) = Q.eval (k:ℚ)+r k) ∧
      ∀ (i : ℕ) (c b : Fin i → ℕ), ∃ S : ℚ[X], ∃ E : ℕ → ℚ[X],
        (∀ k, E (k+p)=E k) ∧ (∀ k j, i<j → (E k).coeff j=0) ∧
        (∀ k, (E k).coeff i = (∏ j, (c j : ℚ))*r k) ∧
        ∀ k, (Nat.card (Wedge n a p U k c b) : ℚ) = S.eval (k:ℚ)+(E k).eval (k:ℚ) := by
  obtain ⟨Q,r,hr,hq⟩ := moment_split (n := n) ha hp hU 1
  refine ⟨Q,r,hr,?_,?_⟩
  · intro k
    let := capFinite n a p U k ha hp hU
    let := Fintype.ofFinite (Cap n a p U k)
    simpa [moment,Nat.card_eq_fintype_card] using hq k
  · intro i c b
    obtain ⟨S,E,hep,hez,hec,hew⟩ := weighted_split ha hp hU (factors c b) 1 Q r hr hq
    refine ⟨S,E,hep,by simpa [factors] using hez,by simpa [factors,List.map_ofFn,List.prod_ofFn] using hec,?_⟩
    intro k
    exact (wedge_count ha hp hU c b k).trans (hew k)

#print axioms simplex_count
#print axioms bottom_count
#print axioms moment_step
#print axioms antidifference
#print axioms moment_split
#print axioms wedge_periodic_coefficient
end
end KiwiLean.Wave3_7
