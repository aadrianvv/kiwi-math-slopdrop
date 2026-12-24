import KiwiLean.R404.Dec24SortedAxialPaths
import KiwiLean.R404.Dec24PublishedRoundLaw
import KiwiLean.R404.Dec24LengthCalibration
/-! Derive the near-critical mixed six-arm bound in real Euclidean disks
from (i) the CRITICAL Camia–Newman bound (11) and (ii) exactly the
direction of Nolin Theorem 26 (6.1) for the finitely many cyclic words
up to his characteristic length. There is *no identification* of
Camia–Joosten–Meester's differently defined L with Nolin's L.
All round ↔ axial annuli, endpoint conventions, cyclic choice and integer
rounding are implemented. The word-specific prior is used only from the
strong event to the larger critical event, both sandwiching the standard
event; no four-open/two-closed pattern is asserted to be alternating. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Function Clock
open scoped ENNReal Topology
def WindowComparison (p:ℝ→Bias)(L:Bias→ℕ)(K:ℝ) : Prop :=
  ∀ᶠ R:ℝ in atTop, ∀ c:Site,∀ r t:ℕ,1≤r→r+1<t→embeddedWindow (p R) L t →
    ∀ s : {s:Fin 6→Bool//polyWord s}, (siteLaw (p R)).real (wordEvent c r t s.val) ≤
      K * (siteLaw KiwiLean.R398.Arm.critical).real (relaxedGroup c r t s.val)
def CriticalSix (C β:ℝ):Prop := ∀ u v:ℝ,0<u→u<v→∀ᶠ R:ℝ in atTop,∀ c:Site,
    (siteLaw KiwiLean.R398.Arm.critical).real (mixedRound R (scaledEquilateral R c) u v) ≤ C*(u/v)^(2+β)
abbrev WordSet := {s:Fin 6→Bool//polyWord s}
noncomputable local instance : Fintype WordSet := Fintype.ofFinite _

theorem round_of_nolin_words {p:ℝ→Bias}{L:Bias→ℕ}{K C β d:ℝ} (pos:0<d)(kp:0≤K)(cp:0≤C)(bp:0<β)
    (win:∀ᶠ R:ℝ in atTop,embeddedWindow (p R) L (d*R))
    (words:WindowComparison p L K)(critical:CriticalSix C β) :
    ∃ B:ℝ,0≤B ∧ PublishedRound p d B β := by
  let P:=2+β
  have pp:0≤P:=by dsimp [P];linarith
  let N:ℝ:=Fintype.card WordSet
  let B:=max ((128:ℝ)^P) (N*(K*C)*(64:ℝ)^P)
  have by_pos:0≤B:=le_trans (by positivity : 0≤(128:ℝ)^P) (le_max_left _ _)
  refine ⟨B,by_pos,?_⟩
  intro u v up uv diameter
  have vp:0<v:=up.trans uv
  by_cases long:128*u<v
  · have far:8*u<v/8:=by linarith
    have eventual:∀ᶠ R:ℝ in atTop,8*u+R⁻¹<v/8:=by
      have lim:Tendsto (fun R:ℝ=>8*u+R⁻¹) atTop (𝓝 (8*u)):=by simpa using
        (tendsto_const_nhds (x:=8*u)).add tendsto_inv_atTop_zero
      exact lim.eventually_lt_const far
    filter_upwards [words,win,critical (8*u) (v/8) (by positivity) far,eventual,eventually_gt_atTop (4/u)]
       with R comp ok upper rg big c
    have rp:0<R:=(div_pos (by norm_num) up).trans big
    let r:=⌈2*(R*u)⌉₊
    let t:=⌊R*v/2⌋₊
    have ineq:2*(R*u)≤(r:ℝ):=Nat.le_ceil _
    have cceil:(r:ℝ)<2*(R*u)+1:=Nat.ceil_lt_add_one (by positivity)
    have outeq:(t:ℝ)≤R*v/2:=Nat.floor_le (by positivity)
    have ff:R*v/2<(t:ℝ)+1:=Nat.lt_floor_add_one _
    have large:= (div_lt_iff₀ up).mp big
    have lon:=mul_lt_mul_of_pos_left long rp
    have gap':(r:ℝ)+1<(t:ℝ):=by nlinarith only [cceil,ff,large,lon]
    have gap:r+1<t:=by exact_mod_cast gap'
    have r₁:1≤r:=by exact_mod_cast (show (1:ℝ)≤r by nlinarith only [ineq,large])
    have tout:2*(t:ℝ)≤R*v:=by linarith only [outeq]
    have i2:2*((r:ℝ)+1)≤R*(8*u):=by nlinarith only [cceil,large]
    have o2:2*(R*(v/8))≤(t:ℝ)-1:=by nlinarith only [ff,lon,large]
    have window:embeddedWindow (p R) L t:=by
      rcases ok with yes|yes
      · exact Or.inl yes
      · right
        have h:=mul_le_mul_of_nonneg_right diameter rp.le
        nlinarith only [h,outeq,yes,mul_nonneg rp.le vp.le]
    have A (s:WordSet) : (siteLaw (p R)).real (wordEvent c r t s.val) ≤ K*(C*((8*u)/(v/8))^P) :=
      (comp c r t r₁ gap window s).trans (mul_le_mul_of_nonneg_left
        ((measureReal_mono (words_to_round rp c i2 o2 rg s)).trans (upper c)) kp)
    have id:(8*u)/(v/8)=64*(u/v):=by ring
    calc
      _ ≤ _ := measureReal_mono (round_to_words rp c gap ineq tout)
      _ ≤ _ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _s:WordSet,K*(C*((8*u)/(v/8))^P) := Finset.sum_le_sum (fun s _=>A s)
      _ = (N*(K*C)*(64:ℝ)^P)*(u/v)^P := by
        rw [id,Real.mul_rpow (by norm_num) (div_nonneg up.le vp.le)]
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (div_nonneg up.le vp.le) _)
  · filter_upwards with R c
    have h:1≤128*(u/v):=by
      rw [←mul_div_assoc];exact (one_le_div vp).mpr (le_of_not_gt long)
    have H:=Real.one_le_rpow h pp
    rw [Real.mul_rpow (by norm_num) (div_nonneg up.le vp.le)] at H
    exact measureReal_le_one.trans (H.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (div_nonneg up.le vp.le) _)))
#print axioms round_of_nolin_words
end KiwiLean.R404.Triangular.OrdinaryArms
