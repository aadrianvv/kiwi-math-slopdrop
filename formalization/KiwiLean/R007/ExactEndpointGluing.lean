import KiwiLean.R007.FullCuts

/-! Scale-local extension at the sharp exponent. Unlike a constant barrier
across a growing interval, only two individual endpoint cuts are asked
for a positive margin. Every other central test has its original zero
threshold. All comparators are the actual independent geometric wings. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Sharp
open MeasureTheory ProbabilityTheory Filter Real Finset BlockFourier
open scoped ENNReal NNReal Classical Topology

def mark (d k : ℕ) (u : ℝ) : Set (ArrayPair d) := {v | u ≤ raw v k}
def bare (d : ℕ) (y : ℝ) : Set (ArrayPair d) :=
  {v | (∀ k : ℕ, k ≤ d → 0 ≤ raw v k) ∧ y ≤ raw v d}

private theorem cap_mono {d : ℕ} (k : ℕ) {a b : Fin d → ℕ} (h : a ≤ b) :
    cappedMass k a ≤ cappedMass k b := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)

theorem mark_increasing (d k : ℕ) (u : ℝ) : Increasing (mark d k u) := by
  intro x y A B z
  change u ≤ ((cappedMass k x.2:ℕ):ℝ)-cappedMass k x.1 at z
  change u ≤ ((cappedMass k y.2:ℕ):ℝ)-cappedMass k y.1
  exact z.trans (sub_le_sub (by exact_mod_cast cap_mono k B) (by exact_mod_cast cap_mono k A))

theorem bare_central_increasing (d K H : ℕ) : Increasing (centralCuts d K H) := by
  intro x y A B hx k hk hH
  exact (cap_mono k A).trans ((hx k hk hH).trans (cap_mono k B))

theorem collect_zero {d K H : ℕ} (hK : 0 < K) (hH : H ≤ d) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (((centralCuts d K H ∩ mark d K (x*K)) ∩ mark d H (2*y)) ∩ ballot (early K) x) ∩
         ballot (late H) y ⊆ bare d y := by
  rintro v ⟨⟨⟨⟨hc,hm⟩,hn⟩,he⟩,hl⟩
  have hh : 2*y ≤ raw v H := hn
  have right (k : ℕ) (hk : H ≤ k) : y ≤ raw v k := by linarith only [late_bound hk hl,hh]
  refine ⟨fun k _ => ?_,right d hH⟩
  by_cases er : H ≤ k
  · exact hy.trans (right k er)
  by_cases el : K ≤ k
  · exact sub_nonneg.mpr (by exact_mod_cast hc k el (by omega))
  cases k with
  | zero => simp [raw,cappedMass]
  | succ k =>
    have hk : (k.succ:ℝ) ≥ 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hpos : (0:ℝ) < K := by exact_mod_cast hK
    have H' := mul_le_mul_of_nonneg_left (show x*(K:ℝ) ≤ raw v K from hm)
      (by positivity : 0 ≤ (k.succ:ℝ)/K)
    have Eq : (k.succ:ℝ)/K*(x*K) = (k.succ:ℝ)*x := by field_simp
    rw [Eq] at H'
    have h' := mul_le_mul_of_nonneg_right hk hx
    linarith only [H',h',early_bound (le_of_not_ge el) hK he]

theorem finite_end_price {M : ℝ} (hM : 0 < M) {d K H : ℕ} (hK : 0 < K)
    (ord : K ≤ H) (hH : H ≤ d) (x y : ℝ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (bx : x ≤ M*√(K:ℝ)) (by' : y ≤ M*√(d:ℝ)) :
    let μ := pairLaw (boltzTilt M hM) d
    μ.real (centralCuts d K H) * μ.real (mark d K (x*K)) * μ.real (mark d H (2*y)) *
      (x/(160*(M*√(K:ℝ)))) * (y/(160*(M*√(d:ℝ)))) ≤ μ.real (bare d y) := by
  intro μ
  let q := boltzTilt M hM
  have hm := bare_central_increasing d K H
  have hk := mark_increasing d K (x*K)
  have hh := mark_increasing d H (2*y)
  have he := ballot_increasing (early K : Fin d → ℕ) x
  have hl := ballot_increasing (late H : Fin d → ℕ) y
  have h1 := hm.harris hk q
  have h2 := (hm.inter hk).harris hh q
  have h3 := ((hm.inter hk).inter hh).harris he q
  have h4 := (((hm.inter hk).inter hh).inter he).harris hl q
  have A : ∀ i : Fin d, early K i ≤ i.val+1 := fun i => by unfold early; split <;> omega
  have B : ∀ i : Fin d, late H i ≤ i.val+1 := fun i => Nat.sub_le _ _
  have E := weighted_ballot hM _ A _ hK (early_support K) hx bx
  have F := weighted_ballot hM _ B _ (hK.trans_le (ord.trans hH))
    ((card_filter_le _ _).trans (by simp)) hy by'
  exact (mul_le_mul ((mul_le_mul ((mul_le_mul_of_nonneg_right h1 measureReal_nonneg).trans h2) E
    (by positivity) measureReal_nonneg).trans h3) F (by positivity) measureReal_nonneg).trans
    (h4.trans (measureReal_mono (collect_zero hK hH (by linarith) (by linarith))))

#print axioms finite_end_price
end KiwiLean.R007.Switch.Low.Sharp
