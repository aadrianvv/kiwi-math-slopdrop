module

public import KiwiLean.Wave44_5Support.Wave44_5PoleGerms

@[expose] public section

open scoped Topology
open Filter Set
namespace KiwiLean.Wave44_5

def earlierPole (q k : ℕ) (z : ℂ) : Prop :=
  ∃ j < k, z^((2:ℕ)^j) = (q:ℂ)⁻¹

def dyadicPole (q : ℕ) (z : ℂ) : Prop :=
  ∃ j : ℕ, z^((2:ℕ)^j) = (q:ℂ)⁻¹

theorem earlierPole_succ (q k : ℕ) (z : ℂ) :
    earlierPole q (k+1) z ↔ z = (q:ℂ)⁻¹ ∨ earlierPole q k (z^2) := by
  constructor
  · rintro ⟨j,hj,hZ⟩
    cases j with
    | zero => exact Or.inl (by simpa using hZ)
    | succ i =>
      exact Or.inr ⟨i,by omega,by simpa only [pow_succ',pow_mul] using hZ⟩
  · rintro (rfl | ⟨j,hj,hZ⟩)
    · exact ⟨0,by omega,by simp⟩
    · exact ⟨j+1,by omega,by simpa only [pow_succ',pow_mul] using hZ⟩

theorem special_point_initial (q : ℕ) (hq : 2 ≤ q) :
    levelDomain q 0 (((q:ℂ)⁻¹)^2) := by
  have Hq : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  rw [level_zero,norm_pow,norm_inv,Complex.norm_natCast,pow_two]
  calc
    _ = (q:ℝ)⁻¹ := by field_simp
    _ < _ := inv_lt_one_of_one_lt₀ Hq

theorem extension_analytic_at_special (q k : ℕ) (hq : 2 ≤ q) :
    AnalyticAt ℂ (extension q k) (((q:ℂ)⁻¹)^2) ∧
      extension q k (((q:ℂ)⁻¹)^2) = wordSeries q (((q:ℂ)⁻¹)^2) := by
  let b := ((q:ℂ)⁻¹)^2
  have hp := special_point_initial q hq
  have h := wordSeries_analytic q (by omega) b ((level_zero q b).mp hp)
  have he0 := fullExtension_agrees_locally (by omega : 1 ≤ q) hp
  have hek := fullExtension_agrees_locally (by omega : 1 ≤ q)
    (level_domain_mono' (by omega : 1 ≤ q) (Nat.zero_le k) hp)
  exact ⟨h.congr (he0.symm.trans hek),extension_eq_on_smaller (by omega) (Nat.zero_le k) b hp⟩

theorem extension_pole_or_analytic (q : ℕ) (hq : 2 ≤ q) (k : ℕ) (a : ℂ)
    (h : levelDomain q k a) :
    (earlierPole q k a → SimplePole (extension q k) a) ∧
    (¬ earlierPole q k a → AnalyticAt ℂ (extension q k) a) := by
  induction k generalizing a with
  | zero =>
    exact ⟨fun ⟨j,hj,_⟩ => (Nat.not_lt_zero j hj).elim,
      fun _ => wordSeries_analytic q (by omega) a ((level_zero q a).mp h)⟩
  | succ k ih =>
    have H := ih (a^2) ((level_succ q k a).mp h)
    have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    constructor
    · intro HP
      by_cases ha : a = (q:ℂ)⁻¹
      · subst a
        obtain ⟨han,hval⟩ := extension_analytic_at_special q k hq
        have hne : 1-extension q k (((q:ℂ)⁻¹)^2) ≠ 0 := by
          rw [hval]
          exact root_numerator_ne_zero q hq
        exact root_simple_pole q (by omega) han hne
      · have hp : earlierPole q k (a^2) := ((earlierPole_succ q k a).mp HP).resolve_left ha
        have hza : a ≠ 0 := by
          intro hh
          obtain ⟨j,_,hj⟩ := hp
          rw [hh,zero_pow (by positivity),zero_pow (by positivity)] at hj
          exact (inv_ne_zero hqC) hj.symm
        exact pullback_simple_pole q hza (fun h => ha ((denominator_root_iff (by omega) a).mp h)) (H.1 hp)
    · intro hN
      have ha : a ≠ (q:ℂ)⁻¹ := fun hx => hN ((earlierPole_succ q k a).mpr (Or.inl hx))
      have hNA : ¬ earlierPole q k (a^2) := fun hx => hN ((earlierPole_succ q k a).mpr (Or.inr hx))
      have hDen : 1-(q:ℂ)*a ≠ 0 := fun h =>
        ha ((denominator_root_iff (by omega) a).mp h)
      have hInner : AnalyticAt ℂ (fun z : ℂ => extension q k (z^2)) a := (H.2 hNA).comp (f := fun z : ℂ => z^2) (by fun_prop)
      exact ((show AnalyticAt ℂ (fun z : ℂ => (q:ℂ)*z) a by fun_prop).sub hInner).div
        (show AnalyticAt ℂ (fun z : ℂ => 1-(q:ℂ)*z) a by fun_prop) hDen

theorem no_pole_at_or_after_level (q : ℕ) (hq : 2 ≤ q) (k j : ℕ) (a : ℂ)
    (hk : levelDomain q k a) (hj : k ≤ j) :
    a^((2:ℕ)^j) ≠ (q:ℂ)⁻¹ := by
  intro H
  have hh := level_domain_mono' (by omega : 1 ≤ q) hj hk
  unfold levelDomain at hh
  rw [H,norm_inv,Complex.norm_natCast,mul_inv_cancel₀ (by positivity : (q:ℝ) ≠ 0)] at hh
  exact lt_irrefl _ hh

/-- On the open unit disk the meromorphic continuation has exactly the
indicated simple poles, with genuine holomorphic germs elsewhere. -/
theorem fullExtension_exact_poles (q : ℕ) (hq : 2 ≤ q) (a : ℂ) (ha : ‖a‖ < 1) :
    (SimplePole (fullExtension q) a ↔ dyadicPole q a) ∧
    (¬ dyadicPole q a → AnalyticAt ℂ (fullExtension q) a) := by
  obtain ⟨k,hk⟩ := some_level_of_norm_lt_one q (by omega) a ha
  have hE := fullExtension_agrees_locally (by omega : 1 ≤ q) hk
  have H := extension_pole_or_analytic q hq k a hk
  have hD (hp : dyadicPole q a) : earlierPole q k a := by
    obtain ⟨j,hj⟩ := hp
    refine ⟨j,?_ ,hj⟩
    by_contra! h
    exact no_pole_at_or_after_level q hq k j a hk h hj
  have hA (hN : ¬ dyadicPole q a) : AnalyticAt ℂ (fullExtension q) a :=
    (H.2 (fun ⟨j,_,he⟩ => hN ⟨j,he⟩)).congr hE.symm
  exact ⟨⟨fun hp => by by_contra hN; exact hp.not_continuousAt (hA hN).continuousAt,
      fun hp => (H.1 (hD hp)).congr hE.symm⟩,hA⟩

theorem fullExtension_meromorphic (q : ℕ) (hq : 2 ≤ q) :
    MeromorphicOn (fullExtension q) {a | ‖a‖ < 1} := by
  intro a ha
  have H := fullExtension_exact_poles q hq a ha
  by_cases h : dyadicPole q a
  · exact (H.1.mpr h).meromorphicAt
  · exact (H.2 h).meromorphicAt

#print axioms fullExtension_exact_poles
#print axioms fullExtension_meromorphic
end KiwiLean.Wave44_5
