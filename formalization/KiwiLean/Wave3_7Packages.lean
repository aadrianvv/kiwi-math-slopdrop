import KiwiLean.Wave3_7Wedge
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Positive dilation packages via repeated convolution of complete residue
systems. The weights are literal multiplicities, with no interpolation or
denominator clearing needed to match the moments. -/
namespace KiwiLean.Wave3_7
open Finset Polynomial
noncomputable section
variable (p : ℕ) [NeZero p]

private def digit (r : ZMod p) := r.val
private def Copies (p : ℕ) : ℕ → Type
  | 0 => PUnit
  | d+1 => ZMod p × Copies p d

private instance copyFintype (d : ℕ) : Fintype (Copies p d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ d ih => exact inferInstanceAs (Fintype (ZMod p × Copies p d))

private def scale : (d : ℕ) → Copies p d → ℕ
  | 0, _ => 1
  | d+1, x => digit p x.1 + scale d x.2

omit [NeZero p] in
private theorem scale_pos (d) (x : Copies p d) : 0 < scale p d x := by
  induction d with
  | zero => exact Nat.zero_lt_one
  | succ d ih => exact Nat.add_pos_right _ (ih x.2)

private theorem kill (d j : ℕ) (hj : j < d) (f : ZMod p → ℚ) (hf : ∑ r, f r = 0) :
    ∑ x : Copies p d, (scale p d x : ℚ)^j * f (scale p d x) = 0 := by
  induction d generalizing j f with
  | zero => omega
  | succ d ih =>
    change (∑ x : ZMod p × Copies p d, ((digit p x.1 + scale p d x.2 : ℕ) : ℚ)^j *
      f ((digit p x.1 + scale p d x.2 : ℕ) : ZMod p)) = 0
    simp only [Nat.cast_add,digit,ZMod.natCast_zmod_val,Fintype.sum_prod_type,add_pow,sum_mul]
    rw [show (∑ r : ZMod p, ∑ x : Copies p d, ∑ i ∈ range (j+1),
        (r.val : ℚ)^i*(scale p d x : ℚ)^(j-i)*j.choose i * f (r+scale p d x)) =
        ∑ i ∈ range (j+1), ∑ r : ZMod p, ∑ x : Copies p d,
        (r.val : ℚ)^i*(scale p d x : ℚ)^(j-i)*j.choose i * f (r+scale p d x) from by
          simp_rw [sum_comm (s := (univ : Finset (Copies p d))) (t := range (j+1))]
          rw [sum_comm]]
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    have translate (r : ZMod p) : ∑ u, f (r+u) = 0 :=
      (Equiv.sum_comp (Equiv.addLeft r) f).trans hf
    by_cases hz : i=0
    · subst i
      rw [sum_comm]
      apply sum_eq_zero
      intro x _
      simp only [pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,← mul_sum]
      rw [show ∑ r, f (r+(scale p d x : ZMod p)) = 0 from (Equiv.sum_comp (Equiv.addRight _) f).trans hf,mul_zero]
    · apply sum_eq_zero
      intro r _
      have h := ih (j-i) (by omega) (fun u => f (r+u)) (translate r)
      calc
        _ = ((r.val : ℚ)^i * j.choose i) * ∑ x : Copies p d,
            (scale p d x : ℚ)^(j-i)*f (r+scale p d x) := by
            rw [mul_sum]; apply sum_congr rfl; intro x _; ring
        _ = 0 := by rw [h,mul_zero]

/-- Every dilation is positive. For each degree through d, its action on
every residue function is exactly a positive multiple of uniform averaging. -/
theorem balanced_dilations (d : ℕ) :
    ∃ (M : List ℕ) (A : ℕ → ℚ), (∀ m ∈ M, 0 < m) ∧ (∀ j, 0 < A j) ∧
      ∀ j ≤ d, ∀ f : ZMod p → ℚ,
        (M.map fun (m : ℕ) => (m:ℚ)^j * f m).sum = A j * ∑ r, f r := by
  classical
  let l := (univ : Finset (Copies p (d+1))).toList
  let M := l.map (scale p (d+1))
  let weight (j : ℕ) := ∑ x : Copies p (d+1), (scale p (d+1) x : ℚ)^j
  have pp : (0 : ℚ) < p := by exact_mod_cast NeZero.pos p
  have has (k : ℕ) : Nonempty (Copies p k) := by
    induction k with
    | zero => exact ⟨PUnit.unit⟩
    | succ k ih => exact ⟨(0,ih.some)⟩
  let := has (d+1)
  have wp (j) : 0 < weight j := sum_pos (fun x _ => pow_pos (by exact_mod_cast scale_pos p _ x) _) univ_nonempty
  refine ⟨M,fun j => weight j/p,?_,fun j => div_pos (wp j) pp,?_⟩
  · intro m hm
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
    exact scale_pos p _ _
  · intro j hj f
    let avg := (∑ u, f u)/(p : ℚ)
    have avg_id : (p:ℚ)*avg = ∑ u, f u := by unfold avg; field_simp
    have zsum : ∑ r, (f r-avg) = 0 := by simp [sum_sub_distrib,ZMod.card,avg_id]
    have zero := kill p (d+1) j (by omega) (fun r => f r-avg) zsum
    simp only [mul_sub,sum_sub_distrib,← sum_mul] at zero
    change (l.map (scale p (d+1)) |>.map _).sum = _
    simp only [List.map_map,l,Finset.sum_map_toList,Function.comp_apply]
    rw [← avg_id]
    have hh : weight j/p * ((p:ℚ)*avg) = weight j*avg := by field_simp
    rw [hh]
    exact sub_eq_zero.mp zero

private theorem distribute (M : List ℕ) (d : ℕ) (g : ℕ → ℚ) (h : ℕ → ℕ → ℚ) :
    (M.map fun m => g m + ∑ j ∈ range d, h m j).sum =
      (M.map g).sum + ∑ j ∈ range d, (M.map fun m => h m j).sum := by
  induction M with
  | nil => simp
  | cons m M ih => simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]; ring

/-- A list of actual positive dilations realizes simultaneous uniform residue
averaging in the lattice count of the weighted wedge, through every degree. -/
theorem balanced_wedge_given_cap (n a U i : ℕ) (ha : 0<a) (hU : 0<U) (c b : Fin i → ℕ)
    (Q : ℚ[X]) (r : ℕ → ℚ) (hr : ∀ k, r (k+p)=r k)
    (hq : ∀ k, (Nat.card (Cap n a p U k) : ℚ) = Q.eval (k:ℚ)+r k) :
    ∃ (M : List ℕ) (A : ℕ → ℚ) (S : ℚ[X]) (E : ℕ → ℚ[X]),
      (∀ m ∈ M, 0<m) ∧ (∀ j, 0<A j) ∧
      (∀ k, E (k+p)=E k) ∧ (∀ k j, i<j → (E k).coeff j=0) ∧
      (∀ k, (E k).coeff i = (∏ j, (c j : ℚ))*r k) ∧
      (∀ k, (Nat.card (Wedge n a p U k c b) : ℚ) = S.eval (k:ℚ)+(E k).eval (k:ℚ)) ∧
      ∀ k, (M.map fun m => (Nat.card (Wedge n a p U (m*k) c b) : ℚ)).sum =
        (M.map fun (m : ℕ) => S.eval ((m:ℚ)*k)).sum +
          ∑ j ∈ range (i+1), (k:ℚ)^j*A j*∑ r : ZMod p, (E ((r*k).val)).coeff j := by
  obtain ⟨S,E,hep,hez,hec,hew⟩ := wedge_given_cap n a p U ha (NeZero.pos p) hU Q r hr hq i c b
  obtain ⟨M,A,hM,hA,hbal⟩ := balanced_dilations p i
  refine ⟨M,A,S,E,hM,hA,hep,hez,hec,hew,?_⟩
  have emod (l t : ℕ) : E (l+p*t)=E l := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ,← Nat.add_assoc,hep,ih]
  have evalmod (l : ℕ) : E ((l : ZMod p).val) = E l := by
    rw [ZMod.val_natCast]
    exact (emod (l%p) (l/p)).symm.trans (congrArg E (Nat.mod_add_div l p))
  intro k
  have eqn (m : ℕ) : (Nat.card (Wedge n a p U (m*k) c b) : ℚ) =
      S.eval ((m:ℚ)*k) + ∑ j ∈ range (i+1), (k:ℚ)^j*((m:ℚ)^j*(E (m*k)).coeff j) := by
    rw [hew,Nat.cast_mul]
    congr 1
    rw [eval_eq_sum_range' ((Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (hez (m*k))).trans_lt (Nat.lt_succ_self i))]
    apply sum_congr rfl
    intro j _
    rw [mul_pow]; ring
  simp_rw [eqn]
  rw [distribute]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hb := hbal j (by simpa using mem_range.mp hj) (fun r => (E ((r*k).val)).coeff j)
  simp only [← Nat.cast_mul,evalmod] at hb
  rw [mul_assoc,← hb]
  clear hM hbal hb
  induction M with
  | nil => simp
  | cons m M ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]

theorem balanced_wedge_count (n a U i : ℕ) (ha : 0<a) (hU : 0<U) (c b : Fin i → ℕ) :
    ∃ (M : List ℕ) (A : ℕ → ℚ) (S : ℚ[X]) (E : ℕ → ℚ[X]),
      (∀ m ∈ M, 0<m) ∧ (∀ j, 0<A j) ∧
      (∀ k, E (k+p)=E k) ∧ (∀ k j, i<j → (E k).coeff j=0) ∧
      (∀ k, (Nat.card (Wedge n a p U k c b) : ℚ) = S.eval (k:ℚ)+(E k).eval (k:ℚ)) ∧
      ∀ k, (M.map fun m => (Nat.card (Wedge n a p U (m*k) c b) : ℚ)).sum =
        (M.map fun (m : ℕ) => S.eval ((m:ℚ)*k)).sum +
          ∑ j ∈ range (i+1), (k:ℚ)^j*A j*∑ r : ZMod p, (E ((r*k).val)).coeff j := by
  obtain ⟨Q,r,hr,hq,_⟩ := wedge_periodic_coefficient n a p U ha (NeZero.pos p) hU
  obtain ⟨M,A,S,E,hM,hA,hep,hez,_,hew,h⟩ := balanced_wedge_given_cap p n a U i ha hU c b Q r hr hq
  exact ⟨M,A,S,E,hM,hA,hep,hez,hew,h⟩

#print axioms balanced_wedge_given_cap
#print axioms balanced_wedge_count

#print axioms balanced_dilations
end
end KiwiLean.Wave3_7
