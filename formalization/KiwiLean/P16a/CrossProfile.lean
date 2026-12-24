module

public import KiwiLean.P16a.TiltedProfile

/-! Tail weight bounds for the three profile types at the crossover. -/

@[expose] public section
namespace KiwiLean.P16a.Cross
open Real Finset

/-- At three entries use a center of L/3 even for a label formed by
combining two supports. In that case the two smaller factors together
satisfy the budget of a single constituent. -/
noncomputable def ref (L L' : ℝ) (r : ℕ) := if r = 3 then L else L'

/-- The uniform negative log weight bound retains a gain for the distance
of the endpoint logs from the profile center. -/
noncomputable def cost (L D L' A B : ℝ) (r : ℕ) :=
  L/3 + D - (A+B)/2 - (|A-ref L L' r/r|+|B-ref L L' r/r|)/200 - 5000

variable {L D L' d : ℝ} {r x y : ℕ} {S : Finset ℕ}

private theorem no_penalty {R : ℝ} (hd : 0 < d) (hR : d ≤ R)
    (hr : 3 ≤ r) (hr' : r ≤ 20) : Tilted.penalty R d r = 0 := by
  have hr₀ : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr₂ : (r:ℝ) ≤ 20 := by exact_mod_cast hr'
  unfold Tilted.penalty
  refine ite_eq_left ((le_div_iff₀ hr₀).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₀.le hr₂ 2) hd.le,hd,hR]

/-- From four entries on, the quantity L' - L'/r - (r-2)d is largest
at four. The additive 150 accounts for rounding the cutoff in type 1. -/
private theorem four (hD : 10^8 ≤ D) (hDL : D ≤ 0.18*L) (hr : 4 ≤ (r:ℝ))
    (hcase : (L' = L ∧ d = L/3-D) ∨ (L'=2*(L-(L/3+0.8*D)) ∧ d=L/3-D) ∨
      (L'=2*(L-(L/3+D)+100) ∧ d=L/3-1.25*D)) :
    L' - L'/r - ((r:ℝ)-2)*d ≤ L/3+D+150 := by
  have hh : 0 ≤ d ∧ L'/4 ≤ 4*d ∧ L' - L'/4 - 2*d ≤ L/3+D+150 := by
    rcases hcase with ⟨hl,hd⟩|⟨hl,hd⟩|⟨hl,hd⟩ <;>
      exact ⟨by linarith,by linarith, by linarith⟩
  obtain ⟨hd,h₁,h₂⟩ := hh
  have h₃ : L'/4 ≤ (r:ℝ)*d := h₁.trans (mul_le_mul_of_nonneg_right hr hd)
  have h₄ : L'/4 - L'/r ≤ ((r:ℝ)-4)*d := by
    have hr₀ : 0 < (r:ℝ) := by linarith
    apply (mul_le_mul_iff_right₀ hr₀).mp
    rw [mul_sub,mul_div_cancel₀ _ hr₀.ne']
    linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h₃)]
  linarith only [h₄,h₂]

private theorem ordinary (hd : 0 < d) (hr : 3 ≤ r) (hc : S.card + 2 = r)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ y ∧ d+10000 ≤ log p)
    (hy : d+10000 ≤ log y) (hx : log y ≤ log x)
    (hs : log x+log y+∑ p ∈ S, log p ≤ L')
    (href : ref L L' r = L') (hp : Tilted.penalty (ref L L' r) d r = 0)
    (hu : L' - L'/r - ((r:ℝ)-2)*d ≤ L/3+D+150) :
    exp (-cost L D L' ⌈log x⌉₊ ⌈log y⌉₊ r) ≤
      ∏ p ∈ S, Tilted.weight (ref L L' r) d r p := by
  unfold cost
  rw [href] at hp ⊢
  refine le_trans (exp_le_exp.mpr ?_) (Tilted.profile hr hc
    (fun p h => ⟨(hS p h).1,(hS p h).2.1⟩) hy hd hx hs)
  rw [hp]
  have hr' : 3 ≤ (r:ℝ) := by exact_mod_cast hr
  linarith only [hu,hr',abs_nonneg ((⌈log x⌉₊:ℝ)-L'/r), abs_nonneg ((⌈log y⌉₊:ℝ)-L'/r)]

/-- For combined labels with three entries, the smaller two together
obey a stronger budget. The resulting linear saving in D pays both
the tail penalty and the endpoint deviations. -/
private theorem triple (hD : 10^8 ≤ D) (hd : 0 < d) (hc : S.card + 2 = 3)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ y ∧ d+10000 ≤ log p)
    (hy : d+10000 ≤ log y) (hx : log y ≤ log x) (hX : log x ≤ L/3+0.8*D)
    (hcase : (L'=2*(L-(L/3+0.8*D)) ∧ d=L/3-D) ∨
      (L'=2*(L-(L/3+D)+100) ∧ d=L/3-1.25*D))
    (hpair : log y + ∑ p ∈ S, log p ≤ L'/2)
    (hp : Tilted.penalty (ref L L' 3) d 3 = 0) :
    exp (-cost L D L' ⌈log x⌉₊ ⌈log y⌉₊ 3) ≤
      ∏ p ∈ S, Tilted.weight (ref L L' 3) d 3 p := by
  obtain ⟨p,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  rw [sum_singleton] at hpair
  obtain ⟨hprime,hpy,hp₀⟩ := hS p (mem_singleton_self _)
  have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr hprime.pos
  have ht := log_le_log hpos (Nat.cast_le.mpr hpy)
  have ha := Nat.ceil_lt_add_one (show 0 ≤ log x by linarith)
  have hb := Nat.ceil_lt_add_one (show 0 ≤ log y by linarith)
  have h₁ : log p + ((⌈log x⌉₊:ℝ)+⌈log y⌉₊)/2 - d ≤ L/3 + 0.9*D + 76 := by
    rcases hcase with ⟨hl,hd'⟩|⟨hl,hd'⟩ <;>
      linarith only [hl,hd',hpair,ht,hX,ha,hb,hD]
  have h₂ : L/3-1.25*D ≤ d := by
    rcases hcase with ⟨_,hd'⟩|⟨_,hd'⟩ <;> linarith only [hd',hD]
  have h₃ : |(⌈log x⌉₊:ℝ)-L/3| ≤ 2*D := by
    apply abs_le.mpr
    constructor <;> linarith only [h₂,hx,hy,Nat.le_ceil (log x),ha,hX,hD]
  have h₄ : |(⌈log y⌉₊:ℝ)-L/3| ≤ 2*D := by
    apply abs_le.mpr
    constructor <;> linarith only [h₂,hx,hy,Nat.le_ceil (log y),hb,hX,hD]
  have h₅ : |log p-L/3| ≤ 2*D := by
    apply abs_le.mpr
    constructor <;> linarith only [h₂,hp₀,ht,hx,hX,hD]
  rw [prod_singleton,Tilted.weight,hp]
  rw [← le_log_iff_exp_le (by positivity),log_div (exp_pos _).ne' hpos.ne',log_exp]
  simp only [cost,ref,ite_true,Nat.cast_ofNat]
  linarith only [h₁,h₃,h₄,h₅,hD]

/-- All three types of label admit the same cost function. For a combined
label at three entries the additional hypothesis is the bound on the two
smaller factors from the pigeonhole principle. -/
theorem profile (hD : 10^8 ≤ D) (hDL : D ≤ 0.18*L)
    (hr : 3 ≤ r) (hr' : r ≤ 20) (hc : S.card + 2 = r)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ y ∧ d+10000 ≤ log p)
    (hy : d+10000 ≤ log y) (hx : log y ≤ log x) (hX : log x ≤ L/3+0.8*D)
    (hs : log x+log y+∑ p ∈ S, log p ≤ L')
    (hcase : (L' = L ∧ d = L/3-D) ∨
      (((L'=2*(L-(L/3+0.8*D)) ∧ d=L/3-D) ∨
        (L'=2*(L-(L/3+D)+100) ∧ d=L/3-1.25*D)) ∧
        (r = 3 → log y + ∑ p ∈ S, log p ≤ L'/2))) :
    let A := ⌈log x⌉₊
    let B := ⌈log y⌉₊
    let F := cost L D L' A B r
    0 ≤ F ∧ exp (-F) ≤ ∏ p ∈ S, Tilted.weight (ref L L' r) d r p := by
  intro A B F
  have hh := hcase.imp_right And.left
  have hd : 0 < d ∧ d ≤ L ∧ d ≤ L' := by
    rcases hh with ⟨hl,hd⟩|⟨hl,hd⟩|⟨hl,hd⟩ <;>
      exact ⟨by linarith only [hD,hDL,hd],by linarith only [hD,hDL,hd],
        by linarith only [hD,hDL,hd,hl]⟩
  have hp := no_penalty hd.1 (show d ≤ ref L L' r by
    unfold ref; split; exact hd.2.1; exact hd.2.2) hr hr'
  have hlower : exp (-F) ≤ ∏ p ∈ S, Tilted.weight (ref L L' r) d r p := by
    by_cases h3 : r = 3
    · subst h3
      rcases hcase with ⟨hl,hd'⟩|⟨hcase,hpair⟩
      · apply ordinary hd.1 hr hc hS hy hx hs (by simp [ref,hl]) hp
        push_cast
        linarith only [hd',hl]
      exact triple hD hd.1 hc hS hy hx hX hcase (hpair rfl) hp
    · have h4 : 4 ≤ (r:ℝ) := by exact_mod_cast (show 4 ≤ r by omega)
      exact ordinary hd.1 hr hc hS hy hx hs (ite_eq_right h3) hp (four hD hDL h4 hh)
  have hub : (∏ p ∈ S, Tilted.weight (ref L L' r) d r p) ≤ 1 := by
    refine prod_le_one₀ (fun p _ => by unfold Tilted.weight; positivity) ?_
    intro p h
    have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr (hS p h).1.pos
    rw [Tilted.weight,hp,div_le_one hpos,← le_log_iff_exp_le hpos,sub_zero]
    exact (sub_le_self _ (by positivity)).trans (hS p h).2.2
  exact ⟨neg_nonpos.mp (exp_le_one_iff.mp (hlower.trans hub)),hlower⟩

end KiwiLean.P16a.Cross
