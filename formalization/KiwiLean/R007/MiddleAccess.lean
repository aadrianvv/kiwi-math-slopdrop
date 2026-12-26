import KiwiLean.R007.MiddleOrder

/-! # A minorization on completed prefixes of uniform partitions -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Middle
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {m w s n : ℕ} {M Q : ℝ}

def ready (n m : ℕ) (Q : ℝ) (u : DurfeeCode) : Prop :=
  ∃ (w : ℕ) (a : ArrayPair m) (x : ArrayPair w), u = ⟨m+w,extendPair a x⟩ ∧
    ((m+w:ℕ):ℝ) ≤ Q*m ∧ x ∈ finished n Q a w

def access (n m : ℕ) (Q : ℝ) : Prop :=
  ∀ E : Set (ArrayPair m), (∀ u ∈ E, |net (temperature n) u| ≤ window*√(m:ℝ)) →
    (pairLaw (originalTilt n) m).real E / 8 ≤
      fraction n (fun u => ready n m Q u ∧ lowWings m u ∈ E)

theorem ready_order (hm : 0 < m) (hm' : (m:ℝ) ≤ temperature n) (hq : 1 ≤ Q)
    (hr : temperature n ≤ Q*m) {u v : DurfeeCode}
    (hu : ready n m Q u) (hv : ready n m Q v)
    (hl : (lowWings m u, lowWings m v) ∈
      lead (temperature n) (margin Q) (window*√(m:ℝ)) m) :
    Dominates u.shape v.shape := by
  obtain ⟨w,a,x,rfl,hw,hx⟩ := hu
  obtain ⟨s,b,y,rfl,hs,hy⟩ := hv
  rw [prefix_ext,prefix_ext] at hl
  exact ordered hm hm' hq hr hw hs hl hx hy

theorem ready_side (hu : ((m+w:ℕ):ℝ) ≤ Q*m)
    {E : Set (ArrayPair m)} {c : ℝ}
    (h : ∀ u ∈ E, c ≤ (tailPairLaw (originalTilt n) m w).real (finished n Q u w)) :
    let q := originalTilt n
    (pairLaw q m).real E * c ≤
      (pairLaw q (m+w)).real {v | (ready n m Q ⟨m+w,v⟩ ∧ lowWings m ⟨m+w,v⟩ ∈ E)
        ∧ sizeOfArrays (m+w) v = n} := by
  intro q
  let F (u : ArrayPair m) := {v : ArrayPair w |
    (ready n m Q ⟨m+w,extendPair u v⟩ ∧ lowWings m ⟨m+w,extendPair u v⟩ ∈ E) ∧
    sizeOfArrays (m+w) (extendPair u v) = n}
  have hh (u : ArrayPair m) : E.indicator (fun _ => c) u ≤ (tailPairLaw q m w).real (F u) := by
    by_cases h' : u ∈ E
    · rw [Set.indicator_of_mem h']
      apply (h u h').trans
      refine measureReal_mono ?_
      intro v hv
      refine ⟨⟨⟨w,u,v,rfl,hu,hv⟩,?_⟩,hv.1⟩
      rwa [prefix_ext]
    rw [Set.indicator_of_notMem h']
    exact measureReal_nonneg
  have hi := (integrable_const (μ:=pairLaw q m) c).indicator (Set.to_countable E).measurableSet
  have hl := integral_mono hi (sections_integrable _ _ F) hh
  rw [integral_indicator_const _ (Set.to_countable E).measurableSet,smul_eq_mul] at hl
  conv_rhs =>
    rw [measureReal_def,←(append_wing_pair_law q m w).measure_preimage
      (Set.to_countable _).measurableSet.nullMeasurableSet,←measureReal_def,real_sections]
  exact hl

theorem access_large :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, 0 < m → (m:ℝ) ≤ Rate.available n →
      window*√(m:ℝ) ≤ tol*√(temperature n) →
      ∀ {Q : ℝ}, 1 ≤ Q → maxSide * temperature n ≤ Q*m → access n m Q := by
  filter_upwards [reserve_large,side_large,finish_price] with n hn hs hf
  intro m hm hm' hr Q hq hu E he
  let p := (pairLaw (originalTilt n) m).real E
  have hp : 0 ≤ p := measureReal_nonneg
  apply le_trans (b:=p/4/2) (le_of_eq (by unfold p; ring))
  apply lower_mixture _ (by positivity) reserve_pos hn
  intro d hd
  obtain ⟨hl,hh⟩ := hs _ hd
  have hd' : (m:ℝ) ≤ d := hm'.trans
    ((half_le_self (mul_pos cut_pos (temperature_pos n)).le).trans hl.le)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.cast_le.mp hd')
  have hw := hh.trans hu
  have hf' := hf hm hm' hr hd hq ((Nat.cast_le.mpr (Nat.le_add_left _ _)).trans hw)
  apply le_trans _ (ready_side hw (fun u hy => hf' u (he u hy)))
  exact le_of_eq (by unfold p; ring)

#print axioms access_large
end KiwiLean.R007.Switch.Low.Middle
