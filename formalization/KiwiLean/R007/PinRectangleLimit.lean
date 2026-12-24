import KiwiLean.R007.PinWindowSqueeze
/-! Remove both the macroscopic anchor and the small-pin convergence
assumptions from the squeezing lemma whenever every fixed interval has a
positive normalized limit. Only the intervals [1,2], [-2,-1], [0,1/n]
and [-1/n,0] are actually used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Filter Real
open scoped Topology
theorem rectangle_prefactor_transfer {F : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {B : ℝ → ℝ → ℝ → ℝ}
    (scale : ∀ t, 0 < a t) (mon : ∀ t, Monotone (F t))
    (pl : ∀ t x y u : ℝ, 0 ≤ u → u ≤ 1 →
      F t x^u * F t y^(1-u) ≤ F t (u*x+(1-u)*y))
    (sand : ∀ l r : ℝ, l < r → ∀ᶠ t in atTop, a t * F t (-r) ≤ B l r t ∧ B l r t ≤ a t * F t (-l))
    (limit : ∀ l r : ℝ, l < r → ∃ z, 0 < z ∧ Tendsto (B l r) atTop (𝓝 z)) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun t => a t * F t 0) atTop (𝓝 C) := by
  let e (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let u (n : ℕ) : ℝ := 2/((n:ℝ)+2)
  have he (n : ℕ) : 0 < e n := by dsimp [e];positivity
  have he1 (n : ℕ) : e n ≤ 1 := by
    dsimp [e];apply (div_le_iff₀ (by positivity)).mpr;simp
  have hu (n : ℕ) : 0 < u n := by dsimp [u];positivity
  have hu1 (n : ℕ) : u n ≤ 1 := by
    dsimp [u];apply (div_le_iff₀ (by positivity)).mpr;simp
  have hz : Tendsto u atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)
  choose c hc clo using fun n => limit 0 (e n) (he n)
  choose d hd dhi using fun n => limit (-(e n)) 0 (neg_lt_zero.mpr (he n))
  obtain ⟨p,hp,pL⟩ := limit 1 2 (by norm_num)
  obtain ⟨q,hq,qL⟩ := limit (-2) (-1) (by norm_num)
  have ank : ∀ᶠ t in atTop, p/2 ≤ a t * F t (-1) ∧ a t * F t 1 ≤ q+1 := by
    filter_upwards [sand 1 2 (by norm_num),sand (-2) (-1) (by norm_num),
       pL.eventually (lt_mem_nhds (show p/2 < p by linarith)),
       qL.eventually (gt_mem_nhds (show q < q+1 by linarith))] with t A B P Q
    constructor
    · exact P.le.trans A.2
    · exact (show a t * F t 1 ≤ _ by simpa only [neg_neg] using B.1).trans Q.le
  apply macro_anchor_transfer (L:=fun n => B 0 (e n)) (U:=fun n => B (-(e n)) 0)
    (ε:=e) (u:=u) (by positivity : 0 < p/2) (Eventually.of_forall scale)
    (Eventually.of_forall mon) ank (fun n => ⟨(he n).le,he1 n⟩) (fun n => (hu n).le) hz _ _ clo dhi
  · intro n
    apply Eventually.of_forall
    intro t
    have H := pl t (-1) (e n) (u n) (hu n).le (hu1 n)
    have E : u n*(-1) + (1-u n)*e n = -(e n) := by
      dsimp [u,e]
      field_simp [show (n:ℝ)+1≠0 by positivity,show (n:ℝ)+2≠0 by positivity] <;> ring
    simpa only [E] using H
  · intro n
    filter_upwards [sand 0 (e n) (he n), sand (-(e n)) 0 (neg_lt_zero.mpr (he n))] with t A H
    exact ⟨A.1,by simpa only [neg_zero] using A.2,by simpa only [neg_zero] using H.1,
      by simpa only [neg_neg] using H.2⟩
#print axioms rectangle_prefactor_transfer
end KiwiLean.R007.Gaussian
