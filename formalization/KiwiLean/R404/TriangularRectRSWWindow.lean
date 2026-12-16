
import KiwiLean.R404.TriangularRectRSWMicro
import KiwiLean.R404.TriangularRectRSWCircuits
import KiwiLean.R404.TriangularPivotalColorSwap
import KiwiLean.R404.TriangularShortcutSegmentCount

/-! # Uniform exact annular RSW at the near-critical parameter

This closes the ordinary circuit estimate conditional on the
literal arm exponents used in the crossing derivative. Both
open and closed circuits use the original annular sampler.
Critical is not in either open Russo parameter interval. -/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set Real MeasureTheory
open KiwiLean.R404.Triangular.Pivotal
open scoped ENNReal Classical
noncomputable section

def betweenCritical (p : Set.Icc (0:ℝ) 1) : Set ℝ :=
  Ioo (min (p:ℝ) (1/2)) (max (p:ℝ) (1/2))

theorem closedCircuit_eq_pullback (c : Site) (t : ℕ) :
    closedShortcutCircuit c t = R398.flipColors ⁻¹' openSurroundingCircuit c t := by
  ext ω
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨C,fun x hx => by
      change (!ω x)=true
      rw [hC x hx]
      rfl⟩
  · rintro ⟨C,hC⟩
    exact ⟨C,fun x hx => by
      have h : (!ω x)=true := hC hx
      simpa using h⟩

theorem measureReal_closedCircuit (p : Set.Icc (0:ℝ) 1) (c : Site) (t : ℕ) :
    (siteLaw p).real (closedShortcutCircuit c t) =
      (siteLaw (unitInterval.symm p)).real (openSurroundingCircuit c t) := by
  rw [closedCircuit_eq_pullback]
  exact (measurePreserving_flipColors p).measureReal_preimage
    (measurableSet_openSurroundingCircuit c t).nullMeasurableSet

theorem exists_circuit_lower_of_armWindow {Λ K B A : ℝ} (Λ0 : 0≤Λ) (K1 : 1≤K)
    (B0 : 0<B) (_A0 : 0<A) :
    ∃ Q R₀ : ℝ, 0<Q ∧ 0<R₀ ∧ ∀ {R : ℝ}, R₀≤R → ∀ {p : Set.Icc (0:ℝ) 1},
      |(p:ℝ)-1/2| ≤Λ*R^(-(3/4:ℝ)) →
      (∀ u : Set.Icc (0:ℝ) 1, (u:ℝ)∈betweenCritical p ∪ betweenCritical (unitInterval.symm p) →
        RectArmPower u ⌊B*R⌋₊ K) →
      ∀ (c : Site) (t : ℕ), 20≤t → (t:ℝ)≤A*R →
        Q ≤ (siteLaw p).real (openSurroundingCircuit c t) ∧
        Q ≤ (siteLaw p).real (closedShortcutCircuit c t) := by
  obtain ⟨δ,q,δ0,q0,_dB,H⟩ := exists_stripWindow_scale Λ0 K1 B0
  let j := max 20 ⌈4*A/δ⌉₊
  let R₀ : ℝ := 2/δ
  refine ⟨(q^(2*j+1))^4,R₀,by positivity,by positivity,?_⟩
  intro R hR p near arms c t ht tR
  have two : 2≤δ*R := by
    have H := (div_le_iff₀ δ0).mp hR
    linarith only [H]
  have R0 : 0<R := (show 0<R₀ by unfold R₀; positivity).trans_le hR
  have δR0 : 0≤δ*R := mul_nonneg δ0.le R0.le
  let m := ⌊δ*R⌋₊
  have m1 : 1≤m := (Nat.le_floor_iff δR0).mpr (by norm_num; linarith only [two])
  have lowerM : δ*R/2≤(m:ℝ) := by
    have f : δ*R < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [f,two]
  have jδ : 4*A≤(j:ℝ)*δ := (div_le_iff₀ δ0).mp
    ((Nat.le_ceil (4*A/δ)).trans (by exact_mod_cast (le_max_right 20 ⌈4*A/δ⌉₊)))
  have casts : 2*(t:ℝ)≤(j:ℝ)*(m:ℝ) := by
    calc
      _ ≤ 2*(A*R) := mul_le_mul_of_nonneg_left tR (by norm_num)
      _ = (4*A)*R/2 := by ring
      _ ≤ ((j:ℝ)*δ)*R/2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right jδ R0.le) (by norm_num)
      _ = (j:ℝ)*(δ*R/2) := by ring
      _ ≤ (j:ℝ)*(m:ℝ) := mul_le_mul_of_nonneg_left lowerM (Nat.cast_nonneg _)
  have range : 2*t≤j*m := by exact_mod_cast casts
  have openProof (a : Set.Icc (0:ℝ) 1) (band : |(a:ℝ)-1/2| ≤Λ*R^(-(3/4:ℝ)))
      (sub : betweenCritical a⊆betweenCritical p ∪ betweenCritical (unitInterval.symm p)) :
      (q^(2*j+1))^4≤(siteLaw a).real (openSurroundingCircuit c t) :=
    (H (show 1≤δ*R by linarith only [two]) band
      (fun u hu => arms u (sub hu))).open_circuit m1 c ht (le_max_left _ _) range
  refine ⟨openProof p near subset_union_left,?_⟩
  rw [measureReal_closedCircuit]
  apply openProof (unitInterval.symm p) _ subset_union_right
  rwa [unitInterval.coe_symm_eq,show 1-(p:ℝ)-1/2=-(↑p-1/2) by ring,abs_neg]

#print axioms exists_circuit_lower_of_armWindow

end
end KiwiLean.R404.Triangular.RectPivotal

