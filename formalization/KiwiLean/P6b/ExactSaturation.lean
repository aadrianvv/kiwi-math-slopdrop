import KiwiLean.P6b.ExactSingleStep
import KiwiLean.P6a.Attainment

/-! The two inequality-constrained optima are attained at the exact
rounded comparison counts, and every threshold optimizer attains
the corresponding count. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Filter
open scoped Classical
noncomputable section

variable {n m e : ℕ} {p : ℝ}

theorem complementary_iff (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (m:ℝ) ≤ p*(n.choose 2:ℝ) ↔ m ≤ n.choose 2 - targetEdges p n := by
  constructor
  · intro hm
    have hu : m ≤ n.choose 2 := Nat.cast_le.mp
      (hm.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hp'))
    have hl : targetEdges p n ≤ n.choose 2 - m := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_sub hu]
      linarith only [hm]
    omega
  · intro hm
    exact (Nat.cast_le.mpr hm).trans (complementary_le hp n)

theorem plus_saturates (hr : Realizes n m e) (hf : (1-p)*(n.choose 2:ℝ) ≤ m)
    (he : fPlus n (1-p) ≤ e) : m = targetEdges p n ∧ e = fPlus n (1-p) := by
  have hh : targetEdges p n ≤ m := Nat.ceil_le.mpr hf
  refine ⟨le_antisymm ?_ hh,le_antisymm
    (le_csSup (bounded_extensions n (1-p)) ⟨m,hr,hf⟩) he⟩
  by_contra! hbad
  obtain ⟨V,_,_,_,rfl,rfl,rfl⟩ := hr
  obtain ⟨d,hd,hgain⟩ := remove_comparison (V := V) (by omega)
  have hc : targetEdges p (Fintype.card V) ≤ comparisons V - 1 := by omega
  have hu : d ≤ fPlus (Fintype.card V) (1-p) :=
    le_csSup (bounded_extensions _ _) ⟨_,hd,Nat.ceil_le.mp hc⟩
  exact hgain.not_ge (hu.trans he)

theorem minus_saturates (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : 0 < n)
    (hr : Realizes n m e) (hf : (m:ℝ) ≤ p*(n.choose 2:ℝ))
    (he : e ≤ fMinus n p) : m = n.choose 2 - targetEdges p n ∧ e = fMinus n p := by
  have hh := (complementary_iff hp hp').mp hf
  refine ⟨le_antisymm hh ?_,le_antisymm he (Nat.sInf_le ⟨m,hr,hf⟩)⟩
  by_contra! hbad
  obtain ⟨V,_,_,_,rfl,rfl,rfl⟩ := hr
  let : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨d,hd,hgain⟩ := add_comparison (V := V) (by omega)
  have hc : comparisons V + 1 ≤ (Fintype.card V).choose 2 - targetEdges p (Fintype.card V) :=
    hbad
  have hl : fMinus (Fintype.card V) p ≤ d :=
    Nat.sInf_le ⟨_,hd,(complementary_iff hp hp').mpr hc⟩
  exact hgain.not_ge (he.trans hl)

theorem exact_attainment (hp : 0 < p) (hp' : p < 1) :
    ∀ᶠ n in atTop,
      Realizes n (targetEdges p n) (fPlus n (1-p)) ∧
      Realizes n (n.choose 2 - targetEdges p n) (fMinus n p) := by
  obtain ⟨_,h⟩ := Scalar.exists_profile
  filter_upwards [eventually_gt_atTop (0:ℕ),
    attain h (sub_pos.mpr hp') (sub_lt_self _ hp) zero_lt_one,
    attain h hp hp' zero_lt_one] with n hn ha hb
  obtain ⟨c,e,hR,hc,_⟩ := ha.1
  obtain ⟨d,f,hS,hd,_⟩ := hb.2
  have hmax : ∃ c, Realizes n c (fPlus n (1-p)) ∧ (1-p)*(n.choose 2 : ℝ) ≤ c :=
    Nat.sSup_mem (s := {e | ∃ c, Realizes n c e ∧ (1-p)*(n.choose 2 : ℝ) ≤ c})
      ⟨e,c,hR,hc⟩ (bounded_extensions n (1-p))
  have hmin : ∃ c, Realizes n c (fMinus n p) ∧ (c : ℝ) ≤ p*(n.choose 2 : ℝ) :=
    Nat.sInf_mem (s := {e | ∃ c, Realizes n c e ∧ (c : ℝ) ≤ p*(n.choose 2 : ℝ)})
      ⟨f,d,hS,hd⟩
  obtain ⟨c',hR',hc'⟩ := hmax
  obtain ⟨d',hS',hd'⟩ := hmin
  exact ⟨(plus_saturates hR' hc' le_rfl).1 ▸ hR',
    (minus_saturates hp.le hp'.le hn hS' hd' le_rfl).1 ▸ hS'⟩

#print axioms plus_saturates
#print axioms minus_saturates
#print axioms exact_attainment
end
end KiwiLean.P6b.Exact
