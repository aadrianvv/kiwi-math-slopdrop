module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Tactic

public section

/-! Kernel proof of Audit 2.5. The final theorem is `feigenbaum_simple_spectrum`.
The binary elimination is a symbolic induction, not a finite catalogue. -/

namespace KiwiLean.Feigenbaum

/-- Backwards Schur-complement step keeps the pivot negative and its gap positive. -/
theorem predecessor_gap {r d rp dp : ℝ} (h : r+2 > 2*|d|)
    (hp : rp = r-2*d+2) (hq : dp^2 = rp*(1-d)) :
    0 < rp ∧ rp+2 > 2*|dp| := by
  have ha := le_abs_self d
  have hb := neg_le_abs d
  have hrp : 0 < rp := by linarith
  have hs : 0 < r+2*d+2 := by linarith
  have hsq : (rp+2)^2 - (2*|dp|)^2 = rp*(r+2*d+2)+4 := by
    rw [mul_pow, sq_abs, hq]
    grind
  have hr : 0 < rp*(r+2*d+2)+4 := by linarith only [mul_pos hrp hs]
  have hA := abs_nonneg dp
  have hgap : 2*|dp| < rp+2 := by
    by_contra! h'
    have hprod := mul_nonneg (show 0 ≤ (2*|dp|)-(rp+2) by linarith)
      (show 0 ≤ (2*|dp|)+(rp+2) by linarith)
    nlinarith
  exact ⟨hrp, hgap⟩

/-- A terminal state with r=d² always satisfies the backwards gap. -/
theorem terminal_gap (d : ℝ) : d^2+2 > 2*|d| := by
  have h := sq_nonneg (|d|-1)
  rw [sub_sq, sq_abs] at h
  nlinarith


/-- The nonzero-pivot repeated-root case forces all effective pivots
before the last level into the negative half-line. -/
theorem backward_negative {n : ℕ} (hn : 0 < n) (x : ℝ) (y d : ℕ → ℝ)
    (hy0 : y 0 = x) (hyn : y n = -x) (hdn : d n = 0)
    (hne : ∀ j < n, y j ≠ 0)
    (hstep : ∀ j < n, y j = y (j+1)+2*d (j+1)-2 ∧
      (d j)^2 = y j*(d (j+1)-1)) :
    (-2 < x ∧ x < 0) ∧ ∀ j < n, y j < 0 := by
  have hn' : n-1 < n := by omega
  have ht := hstep (n-1) hn'
  rw [show n-1+1=n by omega, hyn, hdn] at ht
  have hsq : -y (n-1) = (d (n-1))^2 := by nlinarith only [ht.2]
  have hpos : 0 < -y (n-1) := by
    have hh := hne (n-1) hn'
    have hnn := sq_nonneg (d (n-1))
    by_contra! h
    exact hh (by linarith)
  have hterm : -y (n-1)+2 > 2*|d (n-1)| := by
    rw [hsq]
    exact terminal_gap _
  have hall (j : ℕ) (hj : j ≤ n-1) :
      0 < -y j ∧ -y j+2 > 2*|d j| := by
    refine Nat.decreasingInduction' (P := fun i => 0 < -y i ∧ -y i+2 > 2*|d i|) (m:=j) (n:=n-1) ?_ hj ⟨hpos,hterm⟩
    intro k hk _ hb
    have hs := hstep k (by omega)
    apply predecessor_gap hb.2
    · linarith only [hs.1]
    · nlinarith only [hs.2]
  have hzero := (hall 0 (Nat.zero_le _)).1
  rw [hy0] at hzero
  refine ⟨⟨by linarith only [ht.1,hpos], by linarith⟩, ?_⟩
  intro j hj
  have h := (hall j (by omega)).1
  linarith

end KiwiLean.Feigenbaum

open Polynomial

namespace KiwiLean.Feigenbaum

theorem integral_root_band {x : ℝ} {p : ℤ[X]} (hp : p.Monic)
    (hx : aeval x p = 0) (hs : (p.map (Int.castRingHom ℝ)).Splits)
    (hb : ∀ t : ℝ, IsConjRoot ℚ x t → |t + 1| < 1) : x = -1 := by
  let q := minpoly ℤ x
  let qR := q.map (Int.castRingHom ℝ)
  have hi : IsIntegral ℤ x := ⟨p,hp,hx⟩
  have hm : qR.Monic := (minpoly.monic hi).map _
  have hsplit : qR.Splits := hs.of_dvd (hp.map _).ne_zero
    (Polynomial.map_dvd _ (minpoly.isIntegrallyClosed_dvd hi hx))
  have hr {t : ℝ} (ht : t ∈ qR.roots) : IsConjRoot ℚ x t := by
    apply isConjRoot_of_aeval_eq_zero (hi.tower_top (A := ℚ))
    have hr := (mem_roots hm.ne_zero).mp ht
    rw [ minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (K := ℚ) hi]
    rw [aeval_map_algebraMap]
    simpa [Polynomial.IsRoot, qR, q, Polynomial.aeval_def, Polynomial.eval_map] using hr
  have hxr : x ∈ qR.roots := (mem_roots hm.ne_zero).mpr (by
    simpa [Polynomial.IsRoot, qR, q, Polynomial.aeval_def, Polynomial.eval_map] using
      (minpoly.aeval ℤ x))
  have hne : qR.roots ≠ ∅ := by intro h; simp [h] at hxr
  have hprod : |(qR.roots.map (fun t => -1 - t)).prod| < 1 := by
    apply Multiset.prod_induction_nonempty (fun a : ℝ => |a| < 1)
    · intro a b ha hb'
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right ha.le (abs_nonneg _)).trans_lt (by simpa using hb')
    · simpa using hne
    · intro a ha
      obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp ha
      rw [show -1 - t = -(t+1) by ring, abs_neg]
      exact hb t (hr ht)
  have he : |qR.eval (-1)| < 1 := by
    rw [hsplit.eval_eq_prod_roots_of_monic hm]
    exact hprod
  have hei : qR.eval (-1) = ((q.eval (-1) : ℤ) : ℝ) := by
    simpa [qR] using Polynomial.eval_intCast_map (Int.castRingHom ℝ) q (-1 : ℤ)
  have hz : q.eval (-1) = 0 := by
    by_contra hn
    have hh : (1 : ℝ) ≤ |((q.eval (-1) : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hn
    linarith [hei ▸ he]
  have hx' : IsConjRoot ℚ x (-1 : ℝ) := hr ((mem_roots hm.ne_zero).mpr (by
    show qR.eval (-1) = 0
    simp [hei, hz]))
  have hh : IsConjRoot ℚ (algebraMap ℚ ℝ (-1 : ℚ)) x := by simpa using hx'.symm
  have hf := hh.eq_algebraMap
  simpa using hf

end KiwiLean.Feigenbaum

namespace KiwiLean.Feigenbaum

/-- Both effective entries, defined even at zero for purposes of algebraic transport.
The Schur interpretation is used only up to the first zero pivot. -/
def state {K : Type*} [Field K] (x : K) : ℕ → K × K
  | 0 => (x, 1)
  | j+1 => let (y,d) := state x j; (y - 2*d^2/y, 1+d^2/y)

theorem state_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (x : K) (j : ℕ) :
    (f (state x j).1, f (state x j).2) = state (f x) j := by
  induction j with
  | zero => simp [state]
  | succ j ih =>
    have h₁ := congrArg Prod.fst ih
    have h₂ := congrArg Prod.snd ih
    simp only [state, map_sub, map_mul, map_ofNat, map_div₀, map_pow, map_add, map_one,
      ← h₁, ← h₂]

theorem state_transfer {x t : ℝ} (hi : IsIntegral ℚ x)
    (ht : IsConjRoot ℚ x t) (n : ℕ)
    (hy : (state x n).1 = -x) (hd : (state x n).2 = 0)
    (hne : ∀ j < n, (state x j).1 ≠ 0) :
    (state t n).1 = -t ∧ (state t n).2 = 0 ∧ ∀ j < n, (state t j).1 ≠ 0 := by
  let p := minpoly ℚ x
  let : Fact (Irreducible p) := ⟨minpoly.irreducible hi⟩
  let ax : AdjoinRoot p →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) x (minpoly.aeval ℚ x)
  let at' : AdjoinRoot p →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) t ht.aeval_eq_zero
  let r : AdjoinRoot p := AdjoinRoot.root p
  have hx0 : ax r = x := AdjoinRoot.lift_root _
  have ht0 : at' r = t := AdjoinRoot.lift_root _
  have hxj (j : ℕ) : (ax (state r j).1, ax (state r j).2) = state x j := by
    simpa only [hx0] using state_map ax r j
  have htj (j : ℕ) : (at' (state r j).1, at' (state r j).2) = state t j := by
    simpa only [ht0] using state_map at' r j
  have h₁ : (state r n).1 = -r := ax.injective (by
    simpa only [map_neg, hx0] using (congrArg Prod.fst (hxj n)).trans hy)
  have h₂ : (state r n).2 = 0 := ax.injective (by
    simpa only [map_zero] using (congrArg Prod.snd (hxj n)).trans hd)
  refine ⟨?_, ?_, ?_⟩
  · rw [← congrArg Prod.fst (htj n), h₁, map_neg, ht0]
  · rw [← congrArg Prod.snd (htj n), h₂, map_zero]
  · intro j hj hw
    have he : (state r j).1 = 0 := at'.injective (by
      simpa only [map_zero] using (congrArg Prod.fst (htj j)).trans hw)
    apply hne j hj
    rw [← congrArg Prod.fst (hxj j), he, map_zero]

theorem state_backward_step (x : ℝ) (j : ℕ) (h : (state x j).1 ≠ 0) :
    (state x j).1 = (state x (j+1)).1 + 2*(state x (j+1)).2 - 2 ∧
    ((state x j).2)^2 = (state x j).1 * ((state x (j+1)).2 - 1) := by
  simp only [state]
  constructor <;> field_simp <;> ring

/-- A terminal zero block is impossible at level at least two when
the prior pivots are all nonzero and the input has a split monic integer annihilator. -/
theorem no_double_terminal {x : ℝ} {p : ℤ[X]} (hp : p.Monic) (hx : aeval x p = 0)
    (hs : (p.map (Int.castRingHom ℝ)).Splits) {n : ℕ} (hn : 2 ≤ n)
    (hy : (state x n).1 = -x) (hd : (state x n).2 = 0)
    (hne : ∀ j < n, (state x j).1 ≠ 0) : False := by
  have hv (t : ℝ) (ht : IsConjRoot ℚ x t) :=
    state_transfer (show IsIntegral ℤ x from ⟨p,hp,hx⟩).tower_top ht n hy hd hne
  have hb (t : ℝ) (ht : IsConjRoot ℚ x t) := by
    obtain ⟨hy',hd',hne'⟩ := hv t ht
    exact backward_negative (n := n) (by omega) t
      (fun j => (state t j).1) (fun j => (state t j).2) rfl hy' hd' hne'
      (fun j hj => state_backward_step t j (hne' j hj))
  have hm := integral_root_band hp hx hs (fun t ht => by
    have h := (hb t ht).1
    rw [abs_lt]
    constructor <;> linarith [h.1,h.2])
  have hh := (hb x IsConjRoot.refl).2 1 (by omega)
  rw [hm] at hh
  norm_num [state] at hh

end KiwiLean.Feigenbaum

open Polynomial
namespace KiwiLean.Feigenbaum

theorem square_two_conj {u : ℝ} (hu : u^2 = 2) :
    IsConjRoot ℚ (↑(Real.sqrt 2) : ℂ) (↑u : ℂ) := by
  let p : ℚ[X] := X^2 - C 2
  have hp : p.Monic := monic_X_pow_sub_C _ (by decide)
  have hir : Irreducible p := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · simp [p]
    · intro q hq
      have hh : q^2 = 2 := by simpa [p, Polynomial.IsRoot, sub_eq_zero] using hq
      have hr : (q : ℝ)^2 = 2 := by exact_mod_cast hh
      have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      rcases (sq_eq_sq_iff_eq_or_eq_neg).mp (hr.trans hs.symm) with h | h
      · exact irrational_sqrt_two.ne_rat q h.symm
      · apply irrational_sqrt_two.ne_rat (-q)
        push_cast
        linarith
  have ha (z : ℝ) (hz : z^2 = 2) : aeval (↑z : ℂ) p = 0 := by
    have hh : (↑z : ℂ)^2 = 2 := by exact_mod_cast hz
    simp [p, hh]
  exact (minpoly.eq_of_irreducible_of_monic hir (ha _ (Real.sq_sqrt (by norm_num))) hp).symm.trans
    (minpoly.eq_of_irreducible_of_monic hir (ha _ hu) hp)

theorem real_root_of_real_split {q : ℝ[X]} (hm : q.Monic) (hs : q.Splits)
    {z : ℂ} (hz : (q.map Complex.ofRealHom).eval z = 0) : ∃ t : ℝ, (t : ℂ) = z := by
  rw [(hs.map Complex.ofRealHom).eval_eq_prod_roots_of_monic (hm.map _) ] at hz
  have hz' := Multiset.prod_eq_zero_iff.mp hz
  obtain ⟨w, hw, hwz⟩ := Multiset.mem_map.mp hz'
  rw [hs.roots_map_of_injective (i := Complex.ofRealHom) Complex.ofReal_injective] at hw
  obtain ⟨t, _, rfl⟩ := Multiset.mem_map.mp hw
  exact ⟨t, (sub_eq_zero.mp hwz).symm⟩


theorem first_zero_not_double {x : ℝ} {p : ℤ[X]} (hp : p.Monic) (hx : aeval x p = 0)
    (hs : (p.map (Int.castRingHom ℝ)).Splits) (j : ℕ)
    (hj : (state x j).1 = 0) (hne : ∀ i < j, (state x i).1 ≠ 0) :
    (state x j).2 ≠ 0 := by
  intro hd
  rcases j with _ | k
  · norm_num [state] at hd
  have hh := state_backward_step x k (hne k (by omega))
  rw [hj, hd] at hh
  have hsquare : ((state x k).2)^2 = 2 := by rw [hh.2, hh.1]; norm_num
  have hminus : (state x k).1 = -2 := by linarith [hh.1]
  rcases k with _ | l
  · norm_num [state] at hsquare
  let E := algebraicClosure ℚ ℂ
  have hpC (z : ℂ) : aeval z p = ((p.map (Int.castRingHom ℝ)).map Complex.ofRealHom).eval z := by
    rw [Polynomial.map_map, Polynomial.eval_map]
    congr 1
  have hiC : aeval (x : ℂ) p = 0 := by
    rw [hpC]
    change ((p.map (Int.castRingHom ℝ)).map Complex.ofRealHom).eval (Complex.ofRealHom x) = 0
    rw [Polynomial.eval_map_apply]
    have hh : (p.map (Int.castRingHom ℝ)).eval x = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hx
    rw [hh, map_zero]
  have hi : IsIntegral ℤ (x : ℂ) := ⟨p,hp,hiC⟩
  let a : E := ⟨(x : ℂ), mem_algebraicClosure_iff'.mpr hi.tower_top⟩
  let g : E →+* ℂ := E.val.toRingHom
  have hag : g a = (x : ℂ) := rfl
  have hm (i : ℕ) :
      (g (state a i).1, g (state a i).2) =
        ((↑(state x i).1 : ℂ), (↑(state x i).2 : ℂ)) := by
    rw [state_map, hag]
    exact (state_map Complex.ofRealHom x i).symm
  have hcc := square_two_conj hsquare
  have hci : IsIntegral ℚ (↑(Real.sqrt 2) : ℂ) :=
    ⟨X^2-C 2, monic_X_pow_sub_C _ (by decide), by
      have hh : (↑(Real.sqrt 2) : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      simp [hh]⟩
  let b : E := ⟨↑(Real.sqrt 2), mem_algebraicClosure_iff'.mpr hci⟩
  have hgb : g b = ↑(Real.sqrt 2) := rfl
  have hb : IsConjRoot ℚ b (state a (l+1)).2 := by
    apply (isConjRoot_algHom_iff E.val).mp
    change IsConjRoot ℚ (g b) (g (state a (l+1)).2)
    have hh := congrArg Prod.snd (hm (l+1))
    change g (state a (l+1)).2 = ↑(state x (l+1)).2 at hh
    rw [hgb, hh]
    exact hcc
  obtain ⟨σ, hσ⟩ := hb.exists_algEquiv
  let f : E →+* ℂ := g.comp σ.toRingEquiv.toRingHom
  have hroot : ((p.map (Int.castRingHom ℝ)).map Complex.ofRealHom).eval (f a) = 0 := by
    rw [← hpC]
    have ha : aeval a p = 0 := by
      apply g.injective
      rw [g.map_zero]
      have he := map_aeval_eq_aeval_map (φ := RingHom.id ℤ) (ψ := g)
        (by ext; simp) p a
      simpa [hag, hiC] using he
    have he := map_aeval_eq_aeval_map (φ := RingHom.id ℤ) (ψ := f)
      (by ext; simp) p a
    simpa [ha] using he.symm
  obtain ⟨t, ht⟩ := real_root_of_real_split (hp.map _) hs hroot
  have hm' (i : ℕ) :
      (f (state a i).1, f (state a i).2) =
        ((↑(state t i).1 : ℂ), (↑(state t i).2 : ℂ)) := by
    rw [state_map, ← ht]
    exact (state_map Complex.ofRealHom t i).symm
  have htD : (state t (l+1)).2 = Real.sqrt 2 := Complex.ofReal_injective (by
    exact (congrArg Prod.snd (hm' (l+1))).symm.trans (congrArg g hσ))
  have htY : (state t (l+1)).1 = -2 := by
    have hh : (state a (l+1)).1 = -2 := g.injective (by
      simpa [hminus, map_ofNat] using congrArg Prod.fst (hm (l+1)))
    apply Complex.ofReal_injective
    simpa [hh, map_ofNat] using (congrArg Prod.fst (hm' (l+1))).symm
  have htne : (state t l).1 ≠ 0 := by
    intro hz
    have h := congrArg Prod.fst (hm' l)
    simp only [hz, Complex.ofReal_zero] at h
    have h' := f.injective (h.trans f.map_zero.symm)
    apply hne l (by omega)
    apply Complex.ofReal_injective
    simpa [h'] using (congrArg Prod.fst (hm l)).symm
  have hs' := state_backward_step t l htne
  rw [htD, htY] at hs'
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hnon := Real.sqrt_nonneg (2:ℝ)
  have hlo : 1 < Real.sqrt 2 := by nlinarith
  have hhi : Real.sqrt 2 < 2 := by nlinarith
  have hh' : (state t l).1 < 0 := by linarith [hs'.1]
  have hc := mul_neg_of_neg_of_pos hh' (sub_pos.mpr hlo)
  nlinarith only [hc, hs'.2, sq_nonneg (state t l).2]

end KiwiLean.Feigenbaum

namespace KiwiLean.Feigenbaum

/-- At the first zero pivot the coarse endpoints alternate, and the midpoint
variables are uniquely determined in succession by the coarse equations.
Thus evaluation at the left endpoint is injective on the nullspace. -/
theorem first_zero_left_injective (m : ℕ) {d : ℝ} (hd : d ≠ 0)
    (C : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ))
    (u : ℕ → ℝ) (v : ℕ → ℝ)
    (huv : ∀ i < m, u i + u (i+1) = 0)
    (hc : ∀ i ≤ m, C u i = d * ((if i = 0 then 0 else v (i-1)) +
      (if i < m then v i else 0)))
    (hout : ∀ i > m, u i = 0) (h0 : u 0 = 0) :
    u = 0 ∧ ∀ i < m, v i = 0 := by
  have hU (i : ℕ) : i ≤ m → u i = 0 := by
    induction i with
    | zero => exact fun _ => h0
    | succ i ih =>
      intro hi
      have hh := huv i (by omega)
      rw [ih (by omega), zero_add] at hh
      exact hh
  have hUz : u = 0 := by
    funext i
    change u i = 0
    by_cases h : i ≤ m
    · exact hU i h
    · exact hout i (by omega)
  refine ⟨hUz, fun i => ?_⟩
  induction i with
  | zero =>
    intro h
    have hh := hc 0 h.le
    rw [hUz, map_zero] at hh
    simp [h, hd, eq_comm] at hh
    exact hh
  | succ i ih =>
    intro h
    have hh := hc (i+1) h.le
    rw [hUz, map_zero] at hh
    simp [h, ih (by omega), hd, eq_comm] at hh
    exact hh

/-- The actual two-endpoint Schur step for adjacent copies. Coarse edges
outside the interval enter only through the two external loads. -/
theorem midpoint_elimination {x a d l m r L R : ℝ} (hy : 2*a-x ≠ 0) :
    (a*l-d*m-r = L ∧ (2*a-x)*m = d*(l+r) ∧ a*r-d*m-l = R) ↔
    (m = d*(l+r)/(2*a-x) ∧
      (a-d^2/(2*a-x))*l-(1+d^2/(2*a-x))*r = L ∧
      (a-d^2/(2*a-x))*r-(1+d^2/(2*a-x))*l = R) := by
  have he : (2*a-x)*m = d*(l+r) ↔ m = d*(l+r)/(2*a-x) := by
    rw [eq_div_iff hy, mul_comm m]
  have hL : a*l-d*(d*(l+r)/(2*a-x))-r =
      (a-d^2/(2*a-x))*l-(1+d^2/(2*a-x))*r := by field_simp; ring
  have hR : a*r-d*(d*(l+r)/(2*a-x))-l =
      (a-d^2/(2*a-x))*r-(1+d^2/(2*a-x))*l := by field_simp; ring
  rw [he]
  constructor
  · rintro ⟨hl, hm, hr⟩
    exact ⟨hm, hL ▸ (hm ▸ hl), hR ▸ (hm ▸ hr)⟩
  · rintro ⟨hm, hl, hr⟩
    exact ⟨by rw [hm, hL]; exact hl, hm, by rw [hm, hR]; exact hr⟩

/-- An entire layer of eliminated midpoints updates the coarse rows.
The two endpoint rows lose one contribution; each interior row loses two.
The untouched long-edge contribution is the arbitrary linear map C. -/
theorem eliminate_layer (m : ℕ) {x y d : ℝ} (hy : y ≠ 0)
    (C : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)) (u v : ℕ → ℝ)
    (hmid : ∀ i < m, y * v i = d * (u i + u (i+1)))
    (hcoarse : ∀ i ≤ m, (if i=0 ∨ i=m then (y+x)/2 else y) * u i =
      C u i + d*((if i=0 then 0 else v (i-1)) + (if i<m then v i else 0)))
    (hm : 0 < m) :
    ∀ i ≤ m,
      (if i=0 ∨ i=m then ((y-2*d^2/y)+x)/2 else y-2*d^2/y) * u i =
        C u i + (d^2/y)*((if i=0 then 0 else u (i-1)) +
          (if i<m then u (i+1) else 0)) := by
  have hv (i : ℕ) (hi : i < m) : v i = d*(u i+u (i+1))/y := by
    apply (eq_div_iff hy).2
    simpa [mul_comm (v i)] using hmid i hi
  intro i hi
  have hc := hcoarse i hi
  by_cases h0 : i = 0
  · subst i
    simp [hm, hv 0 hm] at hc ⊢
    linear_combination (norm := (field_simp [hy]; ring)) hc
  by_cases hM : i = m
  · subst i
    have hh : m-1+1=m := by omega
    simp [h0, hv (m-1) (by omega), hh] at hc ⊢
    linear_combination (norm := (field_simp [hy]; ring)) hc
  · have hh : i-1+1=i := by omega
    have hil : i < m := by omega
    simp [h0, hM, hil, hv i hil, hv (i-1) (by omega), hh] at hc ⊢
    linear_combination (norm := (field_simp [hy]; ring)) hc

end KiwiLean.Feigenbaum

open Polynomial
namespace KiwiLean.Feigenbaum

/-- Operator adding the two nearest-neighbour coordinates on the finite interval. -/
noncomputable def near (m : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun u i := (if i=0 then 0 else u (i-1)) + (if i<m then u (i+1) else 0)
  map_add' u v := by
    funext i
    by_cases h0 : i=0
    · subst i
      by_cases hm : 0 < m <;> simp [hm]
    · by_cases hm : i<m <;> simp [h0,hm,add_add_add_comm]
  map_smul' c u := by
    funext i
    by_cases h0 : i=0 <;> by_cases hm : i<m <;> simp [h0,hm,mul_add]

/-- At each scale add the path edges; the other edges are exactly the graph
on the even vertices. No additional long edges touch any odd vertex. -/
noncomputable def neighbors : ℕ → (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)
  | 0 => near 1
  | n+1 => near (2^(n+1)) + {
      toFun u i := if i%2=0 then neighbors n (fun j => u (2*j)) (i/2) else 0
      map_add' u v := by
        funext i
        by_cases h : i%2=0
        · have hv : (fun j => (u+v) (2*j)) = (fun j => u (2*j)) + (fun j => v (2*j)) := rfl
          simp only [ite_eq_left h, Pi.add_apply]
          exact congrFun ((congrArg (neighbors n) hv).trans ((neighbors n).map_add _ _)) _
        · simp [h]
      map_smul' c u := by
        funext i
        by_cases h : i%2=0
        · have hv : (fun j => (c • u) (2*j)) = c • (fun j => u (2*j)) := rfl
          simp only [ite_eq_left h, Pi.smul_apply, RingHom.id_apply]
          exact congrFun ((congrArg (neighbors n) hv).trans ((neighbors n).map_smul c _)) _
        · simp [h] }

noncomputable def residual (n : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i%2=0 then match n with
    | 0 => 0
    | k+1 => neighbors k (fun j => u (2*j)) (i/2)
  else 0

def Supported (n : ℕ) (u : ℕ → ℝ) : Prop := ∀ i > 2^n, u i = 0

def Equations (n : ℕ) (x y d : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ i ≤ 2^n,
    (if i=0 ∨ i=2^n then (y+x)/2 else y)*u i =
      residual n u i + d*near (2^n) u i

theorem residual_even (k i : ℕ) (u : ℕ → ℝ) :
    residual (k+1) u (2*i) = neighbors k (fun j => u (2*j)) i := by
  simp [residual]

theorem residual_odd (k i : ℕ) (u : ℕ → ℝ) :
    residual (k+1) u (2*i+1) = 0 := by
  simp [residual]

theorem neighbors_eq_residual_add (n : ℕ) (u : ℕ → ℝ) (i : ℕ) :
    neighbors n u i = residual n u i + near (2^n) u i := by
  cases n
  · simp [neighbors,residual]
  · simp [neighbors,residual,add_comm]

theorem layer_split (k : ℕ) (x y d : ℝ) (u : ℕ → ℝ)
    (h : Equations (k+1) x y d u) :
    (∀ i < 2^k, y*u (2*i+1) = d*(u (2*i)+u (2*(i+1)))) ∧
    (∀ i ≤ 2^k, (if i=0 ∨ i=2^k then (y+x)/2 else y)*u (2*i) =
       neighbors k (fun j => u (2*j)) i +
         d*((if i=0 then 0 else u (2*(i-1)+1))+(if i<2^k then u (2*i+1) else 0))) := by
  have hpow : 2^(k+1)=2*2^k := by ring
  constructor
  · intro i hi
    have hh := h (2*i+1) (by omega)
    rw [hpow,residual_odd] at hh
    change (if 2*i+1=0 ∨ 2*i+1=2*2^k then (y+x)/2 else y)*u (2*i+1) =
      _ + d*((if 2*i+1=0 then 0 else u (2*i+1-1)) +
      (if 2*i+1<2*2^k then u (2*i+1+1) else 0)) at hh
    simpa [show 2*i+1≠0 by omega, show 2*i+1≠2*2^k by omega,
      show 2*i+1<2*2^k by omega, show 2*i+1+1=2*(i+1) by omega] using hh
  · intro i hi
    have hh := h (2*i) (by omega)
    rw [hpow,residual_even] at hh
    change (if 2*i=0 ∨ 2*i=2*2^k then (y+x)/2 else y)*u (2*i) =
      _ + d*((if 2*i=0 then 0 else u (2*i-1)) +
      (if 2*i<2*2^k then u (2*i+1) else 0)) at hh
    by_cases h0 : i=0
    · simp [h0] at hh ⊢
      simpa using hh
    · rw [show 2*i-1=2*(i-1)+1 by omega] at hh
      simpa [show 2*i=0 ↔ i=0 by omega, show 2*i=2*2^k ↔ i=2^k by omega,
        show 2*i<2*2^k ↔ i<2^k by omega] using hh

theorem supported_even {k : ℕ} {u : ℕ → ℝ} (h : Supported (k+1) u) :
    Supported k (fun j => u (2*j)) := by
  intro i hi
  apply h
  have hp : 2^(k+1)=2*2^k := by ring
  omega

theorem equations_reduce (k : ℕ) {x y d : ℝ} {u : ℕ → ℝ}
    (hy : y ≠ 0) (h : Equations (k+1) x y d u) :
    Equations k x (y-2*d^2/y) (1+d^2/y) (fun j => u (2*j)) := by
  obtain ⟨hl,hr⟩ := layer_split k x y d u h
  have hh := eliminate_layer (2^k) hy (neighbors k) (fun j => u (2*j))
    (fun j => u (2*j+1)) hl hr (by positivity)
  intro j hj
  have he := hh j hj
  rw [neighbors_eq_residual_add] at he
  change _ = _ + (d^2/y)*near (2^k) (fun j => u (2*j)) j at he
  linarith only [he, add_mul (1:ℝ) (d^2/y) (near (2^k) (fun j => u (2*j)) j)]

theorem supported_eq_zero_of_parity {k : ℕ} {u : ℕ → ℝ}
    (h : Supported (k+1) u) (he : ∀ i ≤ 2^k, u (2*i) = 0)
    (ho : ∀ i < 2^k, u (2*i+1) = 0) : u = 0 := by
  funext i
  change u i = 0
  by_cases hi : i ≤ 2^(k+1)
  · have hp : 2^(k+1) = 2*2^k := by ring
    by_cases hpar : i%2=0
    · have hidx : 2*(i/2)=i := by omega
      rw [← hidx]
      exact he (i/2) (by omega)
    · have hidx : 2*(i/2)+1=i := by omega
      rw [← hidx]
      exact ho (i/2) (by omega)
  · exact h i (by omega)

theorem supported_zero_injective {k : ℕ} {x d : ℝ} {u : ℕ → ℝ}
    (hd : d ≠ 0) (h : Equations (k+1) x 0 d u) (hs : Supported (k+1) u)
    (h0 : u 0 = 0) : u = 0 := by
  obtain ⟨hl,hr⟩ := layer_split k x 0 d u h
  have hL (i : ℕ) (hi : i < 2^k) : u (2*i) + u (2*(i+1)) = 0 := by
    have hh := hl i hi
    rw [zero_mul] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hd
  -- Subtract the endpoint diagonal term from the coarse operator.
  let diag : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun w i => (if i=0 ∨ i=2^k then (0+x)/2 else 0)*w i
      map_add' := by intro w z; funext i; exact mul_add _ _ _
      map_smul' := by intro c w; funext i; exact mul_left_comm _ _ _ }
  have hc : ∀ i ≤ 2^k, (diag - neighbors k) (fun j => u (2*j)) i =
      d*((if i=0 then 0 else u (2*(i-1)+1))+(if i<2^k then u (2*i+1) else 0)) := by
    intro i hi
    have hh := hr i hi
    change (if i=0 ∨ i=2^k then (0+x)/2 else 0)*u (2*i) - neighbors k (fun j => u (2*j)) i = _
    linarith only [hh]
  obtain ⟨he,ho⟩ := first_zero_left_injective (2^k) hd (diag - neighbors k)
    (fun j => u (2*j)) (fun j => u (2*j+1)) hL hc
    (supported_even hs) (by simpa using h0)
  exact supported_eq_zero_of_parity hs (fun i _ => congrFun he i) ho

theorem terminal_injective {x y d : ℝ} {u : ℕ → ℝ}
    (h : Equations 0 x y d u) (hs : Supported 0 u) (h0 : u 0 = 0)
    (hnd : y ≠ -x ∨ d ≠ 0) : u = 0 := by
  have hL := h 0 (by norm_num)
  have hR := h 1 (by norm_num)
  simp [residual,near,h0] at hL hR
  have h1 : u 1 = 0 := by
    rcases hnd with ha | hd
    · exact hR.resolve_left (by intro h'; apply ha; linarith)
    · exact hL.resolve_left hd
  funext i
  change u i = 0
  by_cases hi : i ≤ 1
  · interval_cases i <;> assumption
  · exact hs i (by simpa using hi)

theorem shifted_eigensolution_injective {x : ℝ} {p : ℤ[X]} (hp : p.Monic)
    (hx : Polynomial.aeval x p = 0) (hs : (p.map (Int.castRingHom ℝ)).Splits)
    (k j : ℕ) (hsize : 2 ≤ j+k)
    (hne : ∀ i < j, (state x i).1 ≠ 0) (u : ℕ → ℝ)
    (hu : Equations k x (state x j).1 (state x j).2 u) (hSup : Supported k u)
    (h0 : u 0 = 0) : u = 0 := by
  induction k generalizing j u with
  | zero =>
    apply terminal_injective hu hSup h0
    by_contra! h
    exact no_double_terminal hp hx hs (by omega) h.1 h.2 hne
  | succ k ih =>
    by_cases h : (state x j).1 = 0
    · exact supported_zero_injective (first_zero_not_double hp hx hs j h hne) (by simpa only [h] using hu) hSup h0
    · have h' : ∀ i < j+1, (state x i).1 ≠ 0 := by
        intro i hi
        by_cases hh : i=j
        · exact hh ▸ h
        · exact hne i (by omega)
      have hr := equations_reduce k h hu
      have he := ih (j+1) (by omega) h' (fun i => u (2*i))
        (by simpa only [state] using hr) (supported_even hSup) (by simpa using h0)
      have hl := (layer_split k x (state x j).1 (state x j).2 u hu).1
      have hev (i : ℕ) : u (2*i) = 0 := congrFun he i
      exact supported_eq_zero_of_parity hSup (fun i _ => hev i) (fun i hi => by
        have hh := hl i hi
        rw [hev i, hev (i+1), add_zero, mul_zero] at hh
        exact (mul_eq_zero.mp hh).resolve_left h)

end KiwiLean.Feigenbaum

open Polynomial
namespace KiwiLean.Feigenbaum

theorem integer_symmetric_annihilator {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (hs : A.IsSymm) {x : ℝ}
    (hx : x ∈ spectrum ℝ (A.map (Int.castRingHom ℝ))) :
    A.charpoly.Monic ∧ aeval x A.charpoly = 0 ∧
      (A.charpoly.map (Int.castRingHom ℝ)).Splits := by
  let B : Matrix V V ℝ := A.map (Int.castRingHom ℝ)
  have hB : B.IsHermitian := by
    ext i j
    change star (B j i) = B i j
    rw [star_trivial]
    exact congrArg (Int.castRingHom ℝ) (congrFun (congrFun hs i) j)
  have he : B.charpoly = A.charpoly.map (Int.castRingHom ℝ) := A.charpoly_map _
  refine ⟨A.charpoly_monic, ?_, he ▸ hB.splits_charpoly⟩
  have hr := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hx
  rw [he] at hr
  simpa [Polynomial.aeval_def, Polynomial.IsRoot, Polynomial.eval_map] using hr

end KiwiLean.Feigenbaum

namespace KiwiLean.Feigenbaum

/-- Feigenbaum edges: unit steps, or an edge of the preceding graph
after dividing both even coordinates by two. -/
@[expose] def Adj : ℕ → ℕ → ℕ → Prop
  | 0, i, j => i+1=j ∨ j+1=i
  | n+1, i, j => (i+1=j ∨ j+1=i) ∨ (i%2=0 ∧ j%2=0 ∧ Adj n (i/2) (j/2))
instance adjDecidable (n i j : ℕ) : Decidable (Adj n i j) := by
  induction n generalizing i j with
  | zero => unfold Adj; infer_instance
  | succ n ih =>
    letI : Decidable (Adj n (i/2) (j/2)) := ih _ _
    unfold Adj
    infer_instance

theorem adj_comm (n i j : ℕ) : Adj n i j ↔ Adj n j i := by
  induction n generalizing i j <;> simp [Adj, or_comm, and_left_comm, *]

theorem adj_irrefl (n i : ℕ) : ¬ Adj n i i := by
  induction n generalizing i <;> simp [Adj, *]

def delta (j : ℕ) : ℕ → ℝ := fun i => if i=j then 1 else 0

theorem neighbors_agree {n : ℕ} {u v : ℕ → ℝ} (h : ∀ i ≤ 2^n, u i = v i)
    {i : ℕ} (hi : i ≤ 2^n) : neighbors n u i = neighbors n v i := by
  induction n generalizing u v i with
  | zero =>
    simp [neighbors_eq_residual_add, residual,near]
    congr 1
    · split <;> (try rfl)
      apply h
      omega
    · split <;> (try rfl)
      apply h
      norm_num at *
      omega
  | succ n ih =>
    rw [neighbors_eq_residual_add, neighbors_eq_residual_add]
    simp only [residual, near, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    · split
      · apply ih
        · intro j hj
          apply h
          have hp : 2^(n+1)=2*2^n := by ring
          omega
        · have hp : 2^(n+1)=2*2^n := by ring
          omega
      · rfl
    · congr 1
      · split
        · rfl
        · apply h
          omega
      · split
        · apply h
          omega
        · rfl

theorem near_delta (n i j : ℕ) (hj : j ≤ 2^n) :
    near (2^n) (delta j) i = if i+1=j ∨ j+1=i then 1 else 0 := by
    have hh : i ≠ 0 → (i-1=j ↔ j+1=i) := fun _ => by omega
    have hm : i+1=j → i < 2^n := fun _ => by omega
    change ((if i=0 then 0 else if i-1=j then 1 else 0) +
      (if i<2^n then if i+1=j then 1 else 0 else 0) : ℝ) = _
    split_ifs <;> (try norm_num) <;> omega
theorem neighbors_delta (n i j : ℕ) (hi : i ≤ 2^n) (hj : j ≤ 2^n) :
    neighbors n (delta j) i = if Adj n i j then 1 else 0 := by
  induction n generalizing i j with
  | zero =>
    rw [neighbors_eq_residual_add, show residual 0 (delta j) i = 0 by simp [residual],
      zero_add, near_delta 0 i j hj]
    rfl
  | succ n ih =>
    rw [neighbors_eq_residual_add, near_delta _ _ _ hj]
    change (if i%2=0 then neighbors n (fun k => delta j (2*k)) (i/2) else 0) +
      (if i+1=j ∨ j+1=i then 1 else 0) = _
    have hp : 2^(n+1)=2*2^n := by ring
    by_cases hI : i%2=0
    · by_cases hJ : j%2=0
      · have he : (fun k => delta j (2*k)) = delta (j/2) := by
          funext k
          simp [delta, show 2*k=j ↔ k=j/2 by omega]
        rw [he, ih (i/2) (j/2) (by omega) (by omega)]
        simp only [hI, hJ, ite_true, Adj, true_and]
        have hno : ¬ (i+1=j ∨ j+1=i) := by omega
        simp [hno]
      · have he : (fun k => delta j (2*k)) = 0 := by
          funext k
          simp [delta, show 2*k≠j by omega]
        simp [he, hI, hJ, Adj]
    · simp [hI, Adj]

abbrev Vert (n : ℕ) := Fin (2^n+1)

def adjacency (n : ℕ) : Matrix (Vert n) (Vert n) ℤ :=
  fun i j => if Adj n i j then 1 else 0

def adjacencyReal (n : ℕ) : Matrix (Vert n) (Vert n) ℝ :=
  (adjacency n).map (Int.castRingHom ℝ)

theorem adjacency_symm (n : ℕ) : (adjacency n).IsSymm := by
  ext i j
  change (if Adj n j i then (1:ℤ) else 0) = (if Adj n i j then 1 else 0)
  exact ite_congr (propext (adj_comm n j i)) (fun _ => rfl) (fun _ => rfl)

theorem adjacency_hermitian (n : ℕ) : (adjacencyReal n).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial]
  exact congrArg (Int.castRingHom ℝ) (congrFun (congrFun (adjacency_symm n) i) j)

def extend {n : ℕ} (u : Vert n → ℝ) : ℕ → ℝ :=
  fun i => if h : i ≤ 2^n then u ⟨i, by omega⟩ else 0

@[simp] theorem extend_of_le {n : ℕ} (u : Vert n → ℝ) (i : ℕ) (h : i ≤ 2^n) :
    extend u i = u ⟨i, by omega⟩ := by simp [extend, h]

theorem extend_supported {n : ℕ} (u : Vert n → ℝ) : Supported n (extend u) := by
  intro i hi
  simp [extend, show ¬ i ≤ 2^n by omega]

theorem mulVec_eq_neighbors (n : ℕ) (u : Vert n → ℝ) (i : Vert n) :
    (Matrix.mulVec (adjacencyReal n) u) i = neighbors n (extend u) i := by
  classical
  have hex : extend u = ∑ j : Vert n, u j • delta j.val := by
    funext a
    by_cases h : a ≤ 2^n
    · let b : Vert n := ⟨a, by omega⟩
      have hh (j : Vert n) : a = j.val ↔ j=b := by
        constructor
        · intro hz
          apply Fin.ext
          exact hz.symm
        · rintro rfl
          rfl
      simp [extend, h, delta, hh]
      rfl
    · have hnot (j : Vert n) : a ≠ j.val := by have := j.isLt; omega
      simp [extend, h, delta, hnot]
  change ∑ j : Vert n, ((adjacency n i j : ℤ) : ℝ) * u j = _
  rw [hex, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul, Pi.smul_apply, neighbors_delta n i j (by have := i.isLt; omega)
    (by have := j.isLt; omega)]
  by_cases hh : Adj n i j <;> simp [adjacency, hh]

theorem zero_on_left (n : ℕ) {x : ℝ} (hn : n=0 ∨ 2 ≤ n)
    (hx : x ∈ spectrum ℝ (adjacencyReal n)) (u : Vert n → ℝ)
    (hu : Matrix.mulVec (adjacencyReal n) u = x • u) (h0 : u 0 = 0) : u = 0 := by
  obtain ⟨hp,hr,hs⟩ := integer_symmetric_annihilator (adjacency n) (adjacency_symm n) hx
  have he : Equations n x x 1 (extend u) := by
    intro i hi
    have hh := congrFun hu (⟨i, by omega⟩ : Vert n)
    rw [mulVec_eq_neighbors, neighbors_eq_residual_add] at hh
    simp only [Pi.smul_apply, smul_eq_mul] at hh
    rw [extend_of_le u i hi]
    have hdiag : (x+x)/2 = x := by ring
    simp only [hdiag, ite_self, one_mul]
    exact hh.symm
  have hh : extend u = 0 := by
    have h00 : extend u 0 = 0 := by simpa [extend] using h0
    rcases hn with rfl | hn
    · exact terminal_injective he (extend_supported u) h00 (Or.inr one_ne_zero)
    · exact shifted_eigensolution_injective hp hr hs n 0 (by omega)
        (by omega) (extend u) he (extend_supported u) h00
  funext i
  have hi : i.val ≤ 2^n := by have := i.isLt; omega
  simpa only [extend_of_le u i.val hi, Pi.zero_apply] using congrFun hh i.val

end KiwiLean.Feigenbaum

namespace KiwiLean.Feigenbaum
open Polynomial

theorem feigenbaum_eigenvalues_injective {n : ℕ} (hn : n = 0 ∨ 2 ≤ n) :
    Function.Injective (adjacency_hermitian n).eigenvalues := by
  let hA := adjacency_hermitian n
  let b := hA.eigenvectorBasis
  let e (i : Vert n) : Vert n → ℝ := ⇑(b i)
  intro i j hij
  by_contra hne
  let w : EuclideanSpace ℝ (Vert n) := (e j 0) • b i - (e i 0) • b j
  have hw (k : Vert n) : w k = e j 0 * e i k - e i 0 * e j k := rfl
  have hi := hA.mulVec_eigenvectorBasis i
  have hj := hA.mulVec_eigenvectorBasis j
  change Matrix.mulVec (adjacencyReal n) (e i) = hA.eigenvalues i • e i at hi
  change Matrix.mulVec (adjacencyReal n) (e j) = hA.eigenvalues j • e j at hj
  change hA.eigenvalues i = hA.eigenvalues j at hij
  have hf : ⇑w = (e j 0) • e i - (e i 0) • e j := rfl
  have he : Matrix.mulVec (adjacencyReal n) (⇑w) = hA.eigenvalues i • ⇑w := by
    rw [hf, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hi,hj, ← hij, smul_sub]
    funext k
    simp [mul_left_comm]
  have hz0 : w 0 = 0 := by rw [hw]; ring
  have hz := zero_on_left n hn (hA.eigenvalues_mem_spectrum_real i) (⇑w) he hz0
  have hwz : w = 0 := by ext k; exact congrFun hz k
  have hrepr : b.toBasis.repr w i = e j 0 := by simp [w,hne]
  rw [hwz, map_zero, Finsupp.zero_apply] at hrepr
  have hze := zero_on_left n hn (hA.eigenvalues_mem_spectrum_real j) (e j) hj hrepr.symm
  have hb : b j = 0 := by ext k; exact congrFun hze k
  exact b.toBasis.ne_zero j hb

/-- Feigenbaum adjacency characteristic polynomials have no repeated
real roots from level two onward, and at level zero. -/
theorem feigenbaum_simple_spectrum {n : ℕ} (hn : n = 0 ∨ 2 ≤ n) :
    (adjacencyReal n).charpoly.roots.Nodup := by
  rw [(adjacency_hermitian n).roots_charpoly_eq_eigenvalues]
  simp only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
  exact Multiset.Nodup.map (feigenbaum_eigenvalues_injective hn) Finset.univ.nodup


theorem adj_dyadic (n i j : ℕ) :
    Adj n i j ↔ ∃ k ≤ n, ∃ q : ℕ,
      (i=q*2^k ∧ j=(q+1)*2^k) ∨ (j=q*2^k ∧ i=(q+1)*2^k) := by
  induction n generalizing i j with
  | zero =>
    simp [Adj]
    constructor
    · rintro (h | h)
      · exact ⟨i,Or.inl ⟨rfl,h.symm⟩⟩
      · exact ⟨j,Or.inr ⟨rfl,h.symm⟩⟩
    · rintro ⟨q,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> simp
  | succ n ih =>
    rw [Adj]
    constructor
    · rintro ((h | h) | ⟨hi,hj,hh⟩)
      · exact ⟨0,by omega,i,Or.inl ⟨by simp,by simpa using h.symm⟩⟩
      · exact ⟨0,by omega,j,Or.inr ⟨by simp,by simpa using h.symm⟩⟩
      · obtain ⟨k,hk,q,hq⟩ := (ih _ _).mp hh
        refine ⟨k+1,by omega,q,?_⟩
        have hI : i=2*(i/2) := by omega
        have hJ : j=2*(j/2) := by omega
        rcases hq with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · exact Or.inl ⟨by rw [hI,ha]; ring, by rw [hJ,hb]; ring⟩
        · exact Or.inr ⟨by rw [hJ,ha]; ring, by rw [hI,hb]; ring⟩
    · rintro ⟨k,hk,q,hq⟩
      cases k with
      | zero =>
        rcases hq with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · left; left; simp at ha hb; omega
        · left; right; simp at ha hb; omega
      | succ k =>
        have hp : ∀ a : ℕ, a * 2^(k+1)=2*(a*2^k) := by intro a; ring
        simp only [hp] at hq
        have hQ : i%2=0 ∧ j%2=0 ∧
            ((i/2=q*2^k ∧ j/2=(q+1)*2^k) ∨ (j/2=q*2^k ∧ i/2=(q+1)*2^k)) := by
          rcases hq with ⟨ha,hb⟩ | ⟨ha,hb⟩
          · rw [ha,hb]; simp
          · rw [ha,hb]; simp
        exact Or.inr ⟨hQ.1,hQ.2.1,(ih _ _).mpr ⟨k,by omega,q,hQ.2.2⟩⟩

theorem triangle_charpoly :
    (adjacencyReal 1).charpoly = (X-C 2)*(X+1)^2 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  have hentry (i j : Vert 1) :
      Matrix.charmatrix (adjacencyReal 1) i j = if i=j then X else -1 := by
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.charmatrix, Matrix.scalar,
      Matrix.diagonal, adjacencyReal, adjacency, Adj, Matrix.map_apply]
  simp only [hentry]
  rw [map_ofNat]
  norm_num
  ring

end KiwiLean.Feigenbaum

#print axioms KiwiLean.Feigenbaum.feigenbaum_simple_spectrum
#print axioms KiwiLean.Feigenbaum.adj_dyadic
#print axioms KiwiLean.Feigenbaum.triangle_charpoly
