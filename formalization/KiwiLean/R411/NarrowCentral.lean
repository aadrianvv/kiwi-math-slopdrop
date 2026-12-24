import KiwiLean.R411.NarrowGaps
import KiwiLean.R411.CapInterpolation

/-! # The second and third derivatives when n ≥ 100 -/
noncomputable section
namespace KiwiLean.R411.Narrow
open Set Central Real NearLarge
open Spline (D sigma)
variable {n k : ℕ} {u : Fin (n-k-1) → ℝ} {i : Fin (n-k-1)} {t a b c d : ℝ} {F : ℝ → ℝ}

def target (k : ℕ) : ℝ := if k = 1 then 0.44 else if k = 2 then 0.438 else 0.4

theorem amplitude_bound (hn : 100 ≤ n) (hk : k = 2 ∨ k = 3)
    (grid : RootData n k u i) (hq : Q u = normalizedQ n k)
    (ht : t ∈ Icc (u i) (scale n k)) :
    (1.046:ℝ)^k * |normalizedV n k t| ≤ target k := by
  have hb := scale_pos (show k < n by omega)
  have hi := grid.pos i
  have ht' := ht.1.trans ht.2
  have hd : 0 ≤ deleted u i (u i) ∧ deleted u i (u i) ≤ 1 := by
    have hh (j) (_ : j ∈ Finset.univ.erase i) : 0 ≤ 1-u i/u j := by
      refine sub_nonneg.mpr ((div_le_one (grid.pos j)).mpr ?_)
      rcases eq_or_ne j i with rfl|hne
      · exact le_rfl
      exact (grid.first j hne).le
    exact ⟨Finset.prod_nonneg hh,Finset.prod_le_one₀ hh
      (fun j _ => sub_le_self _ (div_nonneg hi.le (grid.pos j).le))⟩
  have hV := V_le_first (by omega : k < n) hi.le (by rw [←hq,node_Q_zero grid.pos]) ht
  refine (mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ (1.046:ℝ)^k)).trans ?_
  have he : 0 ≤ 2-u i/scale n k := by linarith [(div_le_one hb).mpr ht']
  rw [V_at_node (by omega) grid.pos hq,abs_mul,abs_mul,abs_neg,abs_of_pos hi,abs_of_nonneg hd.1,
    nodeWeight,abs_of_nonneg (by positivity)]
  have he' : (2-u i/scale n k)*deleted u i (u i) ≤ 2 :=
    (mul_le_of_le_one_right he hd.2).trans (sub_le_self _ (by positivity))
  have hh : u i * ((2-u i/scale n k)/((2*(k:ℝ)+1)*u i))*deleted u i (u i) =
      (2-u i/scale n k)*deleted u i (u i)/(2*(k:ℝ)+1) := by field_simp
  rw [hh]
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he' (by positivity))
    (by positivity : 0 ≤ (1.046:ℝ)^k)) ?_
  rcases hk with rfl|rfl <;> norm_num [target]

theorem central_low (hn : 100 ≤ n) (hk : k = 2 ∨ k = 3)
    (grid : RootData n k u i) (hq : Q u = normalizedQ n k)
    (hf : IntervalAdmissible n a b F) (hl : a ≤ c) (hb : c+2 ≤ b)
    (ht : t ∈ Icc (u i) (scale n k)) :
    |sectionJet n k F c t| ≤ target k := by
  have hkn : k < n := by omega
  have hp := scale_pos hkn
  have hi := grid.pos i
  have ht' := hi.trans_le ht.1
  obtain ⟨s,hs,hs',hδ,hz⟩ : ∃ s, u i ≤ s ∧ s ≤ t ∧ t-s ≤ 0.046*(2*scale n k-t) ∧ Q u s = 0 := by
    by_cases h : t-u i ≤ 0.046*(2*scale n k-t)
    · exact ⟨u i,le_rfl,ht.1,h,node_Q_zero grid.pos i⟩
    obtain ⟨s,hs,hz⟩ := nearby hn (by omega : k ≤ 3) (t := t) ⟨by linarith,ht.2⟩ grid.equation
    exact ⟨s,by linarith [hs.1,ht.2],hs.2,by linarith [hs.1,ht.2],hz⟩
  have hs0 := hi.trans_le hs
  rw [hq] at hz
  have hd : 0 < D n (k+1) := by unfold D; positivity
  have hh := dilate hkn (hf.local hl hb)
    (coord_bounds hp ⟨ht'.le,ht.2⟩).1
    (show coord (scale n k) t ≤ coord (scale n k) s from
      sub_le_sub_left (div_le_div_of_nonneg_right hs' hp.le) _)
    (coord_bounds hp ⟨hs0.le,hs'.trans ht.2⟩).2
    (by unfold coord; field_simp; linarith)
    ((div_eq_zero_iff.mp hz).resolve_right hd.ne')
  rw [localWindow_deriv,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    show c+1-coord (scale n k) t = c+t/scale n k by unfold coord; ring] at hh
  refine le_trans ?_ (amplitude_bound hn hk grid hq ⟨hs,hs'.trans ht.2⟩)
  rw [sectionJet,normalizedV,abs_div,abs_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (abs_nonneg _)

theorem stationary (hn : 100 ≤ n) (hk : k = 2 ∨ k = 3) (hf : JetClass n (sigma n) 0 2 F)
    (hd : d ∈ Ioc (0:ℝ) 1) (hz : iteratedDeriv (k+1) F d = 0) :
    |iteratedDeriv k F d| / D n k ≤ target k := by
  have hn' : 0 < n := by omega
  have hb := scale_pos (show k < n by omega)
  let t := scale n k*d
  have ht := mul_pos hb hd.1
  have ht' : t ≤ scale n k := mul_le_of_le_one_right hb.le hd.2
  have he : 0+t/scale n k = d := by unfold t; rw [zero_add,mul_div_cancel_left₀ _ hb.ne']
  have hk' : k+1 < n := by omega
  obtain ⟨u,i,grid,inc,hq⟩ := chebyshev_nodes hk'
  have hD : 0 < D n k := by unfold D; positivity
  rw [←abs_of_pos hD,←abs_div,←he,←sectionJet]
  rcases lt_or_ge t (u i) with h|h
  · have hs := sectionJet_stationary hk' hf.1 he hz
    have q := near_cap hk' (by omega) (by norm_num : (0:ℝ) < 1) grid inc hq
      (by rw [one_mul] : sigma n ≤ 1*sigma n) le_rfl hf ht h hs
    refine q.trans ?_
    have hβ : 0.5 ≤ beta n k := by
      rw [beta,le_div_iff₀ hb,scale,scale]
      rcases hk with rfl|rfl <;> norm_num <;> nlinarith [show 100 ≤ (n:ℝ) by exact_mod_cast hn]
    have hr : 97 ≤ ((n-k:ℕ):ℝ) := by exact_mod_cast (show 97 ≤ n-k by omega)
    have hh : 48 ≤ ((n-k:ℕ):ℝ)*beta n k := by nlinarith
    have hv := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num) (by norm_num) hh
    refine (add_le_add le_rfl hv).trans ?_
    rcases hk with rfl|rfl <;> norm_num [target]
  exact central_low hn hk grid hq (a := 0) (b := 2) hf le_rfl (by norm_num) ⟨h,ht'⟩

#print axioms stationary
end KiwiLean.R411.Narrow
