module

public import KiwiLean.P16a.PoolSparse
public import KiwiLean.P16a.PoolChoose
public import KiwiLean.P16a.PrimesScale
public import KiwiLean.P16a.Exponent

/-!
For any positive exponent below D(θ), choose the arity attaining D and a
pool of size n^a, with prime cutoff n^u and a < u < 1/r. The strict slack
in the desired lower exponent absorbs the losses in both choices.
-/

@[expose] public section
namespace KiwiLean.P16a
open Filter
open scoped Nat.Prime

private lemma pool_exponents {θ b : ℝ} (hθ : 1/3 < θ) (hθ' : θ < 1)
    (hb : 0 < b) (hD : b < D θ) :
    ∃ (r : ℕ) (a u : ℝ), 3 ≤ r ∧ 0 < a ∧ a < u ∧ u * r < 1 ∧ a < θ ∧
      θ + b * ((r:ℝ)-2) < a * ((r:ℝ)-1) := by
  obtain ⟨r, hr, hterm⟩ := D_attained hθ'
  have hr' : 3 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr₀ : 0 < (r:ℝ) := by linarith
  have hr₁ : 0 < (r:ℝ)-1 := by linarith
  have hr₂ : 0 < (r:ℝ)-2 := by linarith
  rw [hterm, term, lt_div_iff₀ hr₂] at hD
  have hlo : 0 < (θ + b * ((r:ℝ)-2)) / ((r:ℝ)-1) :=
    div_pos (add_pos (by linarith) (mul_pos hb hr₂)) hr₁
  have hhi : (θ + b * ((r:ℝ)-2)) / ((r:ℝ)-1) < 1 / (r:ℝ) := by
    rw [div_lt_iff₀ hr₁, mul_sub (1 / (r:ℝ)), one_div_mul_cancel hr₀.ne']
    linarith
  obtain ⟨a,hal,hau⟩ := exists_between hhi
  obtain ⟨u,hau',hu⟩ := exists_between hau
  have hr₃ : 1 / (r:ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hr'
  exact ⟨r,a,u,hr,hlo.trans hal,hau',(lt_div_iff₀ hr₀).mp hu,
    (hau.trans_le hr₃).trans hθ,(div_lt_iff₀ hr₁).mp hal⟩

/-- The uniform-subset lower bound for arbitrary sequences t = n^(θ+o(1)).
Every positive exponent strictly below D(θ) works. -/
theorem eventually_pool_lower {t : ℕ → ℕ} {θ b : ℝ} (ht : Growth t θ)
    (hθ : 1/3 < θ) (hθ' : θ < 1) (hb : 0 < b) (hD : b < D θ) :
    ∀ᶠ n : ℕ in atTop, ⌊(n:ℝ)^b⌋₊ < f (π n + t n) n := by
  obtain ⟨r,a,u,hr,ha,hau,hu,haθ,hs⟩ := pool_exponents hθ hθ' hb hD
  have hu₀ := ha.trans hau
  have hN := Growth.floor ha
  have hU := Growth.floor hu₀
  have hL := Growth.floor hb
  have hm := hN.add ht
  rw [max_eq_right haθ.le] at hm
  have hθr : θ < a * (r:ℝ) := by
    have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith only [hs, ha, mul_pos hb (by linarith : 0 < (r:ℝ)-2)]
  have hrN := (Growth.const (by omega : 0 < r)).lt hN ha
  filter_upwards [hN.lt_primeCounting hU hu₀ hau, hrN, hm.eventually_le_choose hN ha hθr,
    hm.eventually_sparse_size hL hN hr hs, (hU.pow r).lt Growth.id hu, ht.pos]
    with n hP hrP hchoose hsize hn ht'
  exact f_lower_sparse hP.le hr hrP.le hchoose hsize hn.le ht'

end KiwiLean.P16a
