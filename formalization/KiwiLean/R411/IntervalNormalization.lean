import KiwiLean.R411.StationaryNodal

/-! # Normalizing an interval competitor

Retain the C^(n−1,1) hypothesis at the top derivative. All norm and
Lipschitz estimates are restricted to the given interval, so extending
a representative smoothly outside it does not change the estimates.
-/
noncomputable section
namespace KiwiLean.R411
open NearLarge Set Central
open Spline (D sigma)

def IntervalAdmissible (n : ℕ) (a b : ℝ) (F : ℝ → ℝ) : Prop :=
  ContDiff ℝ (n-1:ℕ) F ∧ (∀ x ∈ Icc a b, |F x| ≤ 1) ∧
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
    |iteratedDeriv (n-1) F x - iteratedDeriv (n-1) F y| ≤ sigma n * |x-y|

def localWindow (F : ℝ → ℝ) (c x : ℝ) := F (c+1-x)
def sectionJet (n k : ℕ) (F : ℝ → ℝ) (c t : ℝ) :=
  iteratedDeriv k F (c+t/scale n k) / D n k

variable {n k : ℕ} {a b c L d : ℝ} {F : ℝ → ℝ}

theorem iterated_compose (i j : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv i (iteratedDeriv j f) = iteratedDeriv (i+j) f := by
  rw [iteratedDeriv_eq_iterate,iteratedDeriv_eq_iterate,iteratedDeriv_eq_iterate,
    Function.iterate_add_apply]

theorem iterated_smooth (hk : k < n) (hf : ContDiff ℝ (n-1:ℕ) F) :
    ContDiff ℝ (n-k-1:ℕ) (iteratedDeriv k F) := by
  rw [contDiff_nat_iff_iteratedDeriv] at hf ⊢
  constructor
  · intro j hj
    rw [iterated_compose]; exact hf.1 _ (by omega)
  · intro j hj
    rw [iterated_compose]; exact hf.2 _ (by omega)

theorem localWindow_deriv (F : ℝ → ℝ) (c x : ℝ) (j : ℕ) :
    iteratedDeriv j (localWindow F c) x = (-1:ℝ)^j * iteratedDeriv j F (c+1-x) := by
  change iteratedDeriv j (fun y => (fun t => F (c+1+t)) (-y)) x = _
  rw [iteratedDeriv_comp_neg j (fun t => F (c+1+t)),iteratedDeriv_comp_const_add,smul_eq_mul,sub_eq_add_neg]

theorem IntervalAdmissible.local (hf : IntervalAdmissible n a b F)
    (hl : a ≤ c) (hu : c+2 ≤ b) : IntervalAdmissible n (-1) 1 (localWindow F c) := by
  have hm (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : c+1-x ∈ Icc a b :=
    ⟨by linarith [hx.2],by linarith [hx.1]⟩
  refine ⟨hf.1.comp (contDiff_const.sub contDiff_id),fun x hx => hf.2.1 _ (hm x hx),?_⟩
  intro x hx y hy
  have he := hf.2.2 _ (hm x hx) _ (hm y hy)
  rw [show c+1-x-(c+1-y) = y-x by ring,abs_sub_comm y] at he
  rw [localWindow_deriv,localWindow_deriv,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact he

theorem sectionJet_smooth (hk : k < n) (hf : ContDiff ℝ (n-1:ℕ) F) (c : ℝ) :
    ContDiff ℝ (n-k-1:ℕ) (sectionJet n k F c) :=
  ((iterated_smooth hk hf).comp (contDiff_const.add (contDiff_id.div_const _))).div_const _

theorem sectionJet_top (hk : k < n) (hf : ContDiff ℝ (n-1:ℕ) F) (c t : ℝ) :
    iteratedDeriv (n-k-1) (sectionJet n k F c) t =
      ((scale n k)⁻¹)^(n-k-1)*iteratedDeriv (n-1) F (c+t/scale n k) / D n k := by
  have hh : ContDiff ℝ (n-k-1:ℕ) (fun u => iteratedDeriv k F (c+u)) :=
    (iterated_smooth hk hf).comp (contDiff_const.add contDiff_id)
  unfold sectionJet
  rw [iteratedDeriv_div_const]
  simp_rw [div_eq_inv_mul]
  rw [iteratedDeriv_comp_const_mul hh,iteratedDeriv_comp_const_add,iterated_compose,
    show n-k-1+k = n-1 by omega]

theorem sectionJet_lip (hk : k < n) (hf : IntervalAdmissible n a b F)
    (hl : a ≤ c) (hu : c+2 ≤ b) : NormalizedLip n k (sectionJet n k F c) := by
  have hb := scale_pos hk
  have hn : 0 < n := by omega
  have hd : 0 < D n k := by unfold D; positivity
  have hm (x : ℝ) (hx : x ∈ Icc 0 (2*scale n k)) : c+x/scale n k ∈ Icc a b :=
    ⟨by linarith [div_nonneg hx.1 hb.le],by linarith [(div_le_iff₀ hb).mpr hx.2]⟩
  intro x hx y hy
  have he := hf.2.2 _ (hm x hx) _ (hm y hy)
  rw [add_sub_add_left_eq_sub,←sub_div,abs_div,abs_of_pos hb] at he
  rw [sectionJet_top hk hf.1,sectionJet_top hk hf.1,←sub_div,←mul_sub,abs_div,abs_mul,
    abs_of_pos hd,abs_of_pos (by positivity : 0 < ((scale n k)⁻¹)^(n-k-1))]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity)) hd.le) (le_of_eq ?_)
  conv => rhs; rw [show n-k = n-k-1+1 by omega,pow_succ]
  rw [inv_pow]
  field_simp

theorem sectionJet_stationary (hk : k+1 < n) (hf : ContDiff ℝ (n-1:ℕ) F)
    {t : ℝ} (hd : c+t/scale n k = d) (hs : iteratedDeriv (k+1) F d = 0) :
    HasDerivAt (sectionJet n k F c) 0 t := by
  have hh := (hf.differentiable_iteratedDeriv k
    (by exact_mod_cast (show k < n-1 by omega)) d).hasDerivAt
  rw [← iteratedDeriv_succ,hs,←hd] at hh
  have hh' := (hh.comp t (((hasDerivAt_id' t).div_const (scale n k)).const_add c)).div_const (D n k)
  rw [zero_mul,zero_div] at hh'
  exact hh'

#print axioms sectionJet_lip
#print axioms sectionJet_stationary
end KiwiLean.R411
