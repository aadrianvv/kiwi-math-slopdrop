import KiwiLean.R418.HiddenOrderGrowth
import Mathlib.Analysis.SpecificLimits.Normed

/-! A direct finite shattering obstruction in the canonical orbit structure. It applies
with tuple variables on both sides, parameters, and arbitrary collisions. Two-dimensional
binary tables alone already force the factorial-normalized *full lower* rate to infinity. -/
namespace KiwiLean.R418
open Filter FirstOrder FirstOrder.Language
open scoped NNReal ENNReal
variable {α : Type*}

private theorem scaled_polynomial_lt_two_pow (C p : ℕ) : ∀ᶠ m : ℕ in atTop,(C*m)^p < 2^m := by
  have conv := (summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) p (by norm_num : ‖(1/2:ℝ)‖<1)).mul_left ((C:ℝ)^p)
  filter_upwards [conv.tendsto_atTop_zero.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with m hm
  have val : (((C:ℝ)*m)^p)/(2:ℝ)^m<1 := by
    simpa only [one_div,inv_pow,div_eq_mul_inv,mul_pow,mul_assoc,Pi.mul_apply,one_pow,one_mul] using hm
  exact_mod_cast (div_lt_one (show (0:ℝ)<2^m by positivity)).mp val

theorem factorial_escape_of_binary_tables (F : ℕ → ℕ) {d : ℕ} (width : 0 < d)
    (mono : Monotone F) (bound : ∀ m : ℕ, (2^m)^m ≤ F (m*d) * (m*d)^(m*d)) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, n.factorial*c^n < F n := by
  let C := (2*d)*(c+1)
  let p := 4*d
  obtain ⟨T,threshold⟩ := eventually_atTop.mp (scaled_polynomial_lt_two_pow C p)
  filter_upwards [eventually_ge_atTop ((T+1)*d)] with n hn
  let m := n/d
  let q := m*d
  have hT : T+1 ≤ m := (Nat.le_div_iff_mul_le width).2 hn
  have hm : 0 < m := by omega
  have hq : q ≤ n := Nat.div_mul_le_self n d
  have hpos : 0 < q := Nat.mul_pos hm width
  have hn' : 0 < n := hpos.trans_le hq
  have len : n ≤ 2*q := by
    have H : d*m+n%d=n := Nat.div_add_mod n d
    have He : q+n%d=n := by simpa only [q,Nat.mul_comm d m] using H
    have hdq : d ≤ q := Nat.le_mul_of_pos_left _ hm
    have hr := Nat.mod_lt n width
    omega
  have scaled : n*(c+1) ≤ C*m := calc
    n*(c+1) ≤ (2*q)*(c+1) := Nat.mul_le_mul_right _ len
    _ = C*m := by dsimp [C,q]; ring
  have nbase : n ≤ C*m := (Nat.le_mul_of_pos_right _ (Nat.succ_pos c)).trans scaled
  have ncbase : n*c ≤ C*m := (Nat.mul_le_mul_left n (Nat.le_succ c)).trans scaled
  have powSize : 2*n ≤ p*m := (Nat.mul_le_mul_left 2 len).trans_eq (by dsimp [p,q]; ring)
  have posBase : 0 < C*m := hn'.trans_le nbase
  by_contra! small
  have hi := (mono hq).trans small
  have hqq : q^q ≤ n^n := (Nat.pow_le_pow_left hq q).trans (Nat.pow_le_pow_right hn' hq)
  have contradiction : (2^m)^m ≤ (C*m)^(p*m) := calc
    (2^m)^m ≤ F q*q^q := bound m
    _ ≤ (n.factorial*c^n)*n^n := Nat.mul_le_mul hi hqq
    _ ≤ (n*c)^n*n^n := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ n.factorial_le_pow)
    _ ≤ (C*m)^n*(C*m)^n := Nat.mul_le_mul (Nat.pow_le_pow_left ncbase n) (Nat.pow_le_pow_left nbase n)
    _ = (C*m)^(2*n) := by rw [two_mul,pow_add]
    _ ≤ (C*m)^(p*m) := Nat.pow_le_pow_right posBase powSize
  have H := Nat.pow_lt_pow_left (threshold m (show T ≤ m by omega)) hm.ne'
  rw [←pow_mul] at H
  exact contradiction.not_gt H


/-- The uniform shattering property for a formula on two finite real tuple sorts
and a finite named real parameter tuple, evaluated in the actual structure. -/
def ShatteredInAction (G : Subgroup (Equiv.Perm α)) {p a b : ℕ}
    (φ : (actionLanguage G).Formula (Fin p ⊕ Fin a ⊕ Fin b)) : Prop :=
  ∀m : ℕ, ∃(s : Fin p→α) (y : Fin m→Fin b→α), ∀bits : Fin m→Bool,∃x : Fin a→α,
      ∀j, φ.Realize (Sum.elim s (Sum.elim x (y j))) ↔ bits j=true

/-- Parameter and coordinate collisions cost at most q^q, rather than invalidating the
injection, since the finite table is encoded in an actual injective q-tuple plus slot addresses. -/
theorem binary_table_bound [Infinite α] (G : Subgroup (Equiv.Perm α)) {p a b : ℕ}
    (φ : (actionLanguage G).Formula (Fin p ⊕ Fin a ⊕ Fin b)) (sh : ShatteredInAction G φ)
    (m : ℕ) (d : ℕ) (hd : d=1+p+a+b) [Finite (TupleOrbits G α (m*d))] :
    (2^m)^m ≤ Nat.card (TupleOrbits G α (m*d))*(m*d)^(m*d) := by
  classical
  let W := Fin m→Fin m→Bool
  obtain ⟨s,y,rows⟩ := sh m
  choose x hit using rows
  let z : α := Classical.arbitrary _
  let slots := Fin m × (Unit ⊕ Fin p ⊕ Fin a ⊕ Fin b)
  let pack (w : W) (slot : slots) : α := Sum.elim (fun _=>z) (Sum.elim s (Sum.elim (x (w slot.1)) (y slot.1))) slot.2
  have len : Fintype.card slots=m*d := by simp [slots,hd,Nat.add_assoc]
  have apart (u v : W) (g : G) (move : ∀t,g • pack u t=pack v t) : u=v := by
    funext i j
    let Vu := Sum.elim s (Sum.elim (x (u i)) (y j)); let Vv := Sum.elim s (Sum.elim (x (v i)) (y j))
    have aligned : (actionLanguageEquiv G g) ∘ Vu=Vv := by
      funext t; rcases t with k|k|k
      · exact move (i,.inr (.inl k))
      · exact move (i,.inr (.inr (.inl k)))
      · exact move (j,.inr (.inr (.inr k)))
    have eq := StrongHomClass.realize_formula (actionLanguageEquiv G g) φ (v:=Vu)
    rw [aligned] at eq
    have hb : u i j=true ↔ v i j=true := (hit (u i) j).symm.trans (eq.symm.trans (hit (v i) j))
    exact Bool.eq_iff_iff.mpr hb
  have H := repeated_tuple_key_bound (G:=G) len pack apart
  simpa only [W,Nat.card_eq_fintype_card (α:=Fin m→Fin m→Bool),Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using H

/-- Macpherson-style shattering implication specialized to the exact orbit-growth
normalization: finite liminf already excludes any IP formula of fixed tuple widths. -/
theorem shattering_liminf_top [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) {p a b : ℕ} (φ : (actionLanguage G).Formula (Fin p ⊕ Fin a ⊕ Fin b))
    (sh : ShatteredInAction G φ) : liminf (rootRate (tupleOrbitSeq G α)) atTop=⊤ := by
  let F (n : ℕ) := Nat.card (TupleOrbits G α n)
  let d := 1+p+a+b
  have width : 0<d := by dsimp [d]; omega
  have raw (m : ℕ) : (2^m)^m ≤ F (m*d)*(m*d)^(m*d) := by
    let : Finite (TupleOrbits G α (m*d)) := oligo _
    exact binary_table_bound G φ sh m d rfl
  by_contra finite
  let A := (liminf (rootRate (tupleOrbitSeq G α)) atTop).toNNReal
  let r := A+1
  have hr : liminf (rootRate (tupleOrbitSeq G α)) atTop < (r : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal finite,ENNReal.coe_lt_coe]
    exact lt_add_one A
  obtain ⟨c,hc⟩ := exists_nat_ge (r:ℝ)
  have grows := factorial_escape_of_binary_tables F width (labelled_orbits_mono oligo) raw c
  obtain ⟨n,hs,hg⟩ := ((frequently_le_pow_of_root_liminf_lt (tupleOrbitSeq G α) r hr).and_eventually grows).exists
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have ll : (F n:ℝ) / (n.factorial:ℝ) ≤ (c:ℝ)^n := by
    exact (show (F n:ℝ) / (n.factorial:ℝ) ≤ (r:ℝ)^n by simpa only [F,tupleOrbitSeq,NNReal.coe_div,NNReal.coe_natCast] using hs).trans
      (pow_le_pow_left₀ r.2 hc _)
  have L := (div_le_iff₀ hf).mp ll
  have R : (n.factorial:ℝ)*(c:ℝ)^n < (F n:ℝ) := by exact_mod_cast hg
  exact (not_lt_of_ge (by simpa only [mul_comm] using L)) R

#print axioms binary_table_bound
#print axioms shattering_liminf_top
end KiwiLean.R418
