module
public import KiwiLean.P16a.TransitionBlocks
public import KiwiLean.P16a.TransitionDensity
public import KiwiLean.P16a.TransitionMany
public import KiwiLean.P16a.TransitionMargin
public import KiwiLean.P16a.TransitionOne
public import KiwiLean.P16a.TransitionRoom
public import KiwiLean.P16a.TransitionScale
public import KiwiLean.P16a.TransitionSizes
public import KiwiLean.P16a.TransitionSplit
public import KiwiLean.P16a.TransitionTail

@[expose] public section
namespace KiwiLean.P16a
open Filter Real Asymptotics Finset Topology
open scoped Nat.Prime

private lemma block_support {m X Y Z r a b B : ℕ} (hm : 0 < m)
    (he : m = X*Y*Z) (hr : m.primeFactors.card = r)
    (ha : X.primeFactors.card ≤ a) (hb : Y.primeFactors.card ≤ b)
    (hab : a+b ≤ B) :
    Z.primeFactors.card ≤ r ∧ r-B ≤ Z.primeFactors.card := by
  subst m
  have hn := Nat.pos_of_mul_pos_left hm
  have hp := Nat.pos_of_mul_pos_right hm
  rw [Nat.primeFactors_mul hp.ne' hn.ne', Nat.primeFactors_mul
    (Nat.pos_of_mul_pos_right hp).ne' (Nat.pos_of_mul_pos_left hp).ne'] at hr
  refine ⟨le_trans (card_le_card subset_union_right) hr.le,?_⟩
  have := (card_union_le (X.primeFactors ∪ Y.primeFactors) Z.primeFactors).trans
    (Nat.add_le_add_right (card_union_le X.primeFactors Y.primeFactors) _)
  omega

theorem transition_upper {t : ℕ → ℕ} {c K : ℝ} (hc : 0 < c) (hc' : c < √2)
    (hk : 4 < K) (hm : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 2*c^2*x*(1-x)+x/K < 1)
    (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ t n ≤ n)
    (hu : Tendsto (fun n : ℕ => log ((n:ℝ)/t n)/√(log n*log (log n))) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, let U := log ((n:ℝ)/t n)
      f (π n+t n) n ≤ ⌈K*(U/log U)⌉₊ := by
  obtain ⟨D,ε,hD,hD',he,he',hk',hgap⟩ := transition_margin hc hc' hk hm
  obtain ⟨s,hs⟩ := exists_nat_gt (1/ε)
  have hs' : 1 ≤ s := Nat.cast_pos.mp (lt_trans (by positivity) hs)
  obtain ⟨H,hsize⟩ := transition_sizes (lt_trans (by positivity) hD) hD' hk he he' hk'
    hgap hs' (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hs |>.le)
  obtain ⟨hj,hl,hlog,_⟩ := transition_scale hc hu
  filter_upwards [ht, transition_room hc hD hk hu s H,transition_one ht hj hl,
    transition_tail ht hj hlog he (1000*s),transition_discard ht hj hlog he,
    transition_density ht hj hs' he] with n ht' hroom hone htail hdisc hd U
  let L := log n
  let h := U/log U
  let R := ⌈K*h⌉₊
  obtain ⟨hL,hU,hh,hH,hD₁,hR,hexp,hL',hroom⟩ := hroom
  have hp : 0 < U := lt_trans zero_lt_one hU
  obtain ⟨hsmall,hbig⟩ := hsize U L h hp (by exact zero_lt_one.trans_le hL) hH hD₁
  apply f_le
  intro A hA ha
  obtain ⟨B,hba,hcase⟩ := transition_split ht'.1 ht'.2 rfl hU hh he (by linarith : ε < 1)
    hA ha hdisc hexp
  have hB := hba.trans hA
  suffices hw : Witness B R by
    obtain ⟨P,hP,hpr,hc'⟩ := hw
    exact ⟨P,hP,hpr,hc'.trans_le (card_le_card (supported_mono hba (Subset.refl P)))⟩
  rcases hcase with ⟨hb,hx⟩|⟨r,hr,hb,hx⟩
  · exact hone R hR _ hsmall B hB hb hx
  obtain ⟨a,b,hab,ha',hb',hc₁⟩ := hbig r hr
  let x := (r:ℝ)/h
  have hx₀ : 0 ≤ x := by unfold x; positivity
  have hx₁ : x ≤ 1+ε := (div_le_iff₀ hh).mpr hr
  let z := 1-x+4*ε
  have hz : 0 < z := by unfold z; linarith
  obtain ⟨hd₁,hd₂,hd₃⟩ := hd x hx₀ hx₁ R hR
  have hr₂ : (r:ℝ) ≤ 2*h := hr.trans (mul_le_mul_of_nonneg_right (by linarith) hh.le)
  refine transition_many (u := U) (z := z) hL hB hs' (exp_pos _) (exp_pos _) ?_
    (fun M hm => htail M r hm hr₂) (hd₁.trans hb) hd₂ hd₃ hc₁
  intro m hm
  obtain ⟨hrm,hlogm,hpow⟩ := hx m hm
  have hmp : 0 < m := (mem_Icc.mp (hB hm)).1
  obtain ⟨X,Y,Z,heq,hX,hY,hx',hy'⟩ := transition_blocks (a := a) (b := b) hmp hL' hlogm
    hpow (by positivity) (by positivity) (hroom z (by unfold z; linarith))
    (by rw [hrm]; exact ha') (by rw [hrm]; exact hb')
  have hp' : 0 < X*Y*Z := heq ▸ hmp
  have hxy := Nat.pos_of_mul_pos_right hp'
  exact ⟨X,Y,Z,heq,(le_log_iff_exp_le (Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right hxy))).mp hX,
    (le_log_iff_exp_le (Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hxy))).mp hY,hx',hy',
    block_support hmp heq hrm hx' hy' hab⟩

end KiwiLean.P16a
