import KiwiLean.R412.InversePrice

/-!
# R412: the cost of the gate opposite a native panel

Absorb all the separate noise losses into the deterministic gap.
For a comparison to the opposite gate its competing price vanishes.
The actual displayed position stays strictly inside the far end
and, in particular, cannot use an artificial prolongation.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {C : R.Catalogue} (A : C.Axes)
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} (D : C.Choice T H W σ) {l : L} {x y : X}

theorem absorb_prices {k L A δ s P Q u v a b : ℝ} (hk : 1 ≤ k)
    (hl : 0 ≤ L) (ha : 2*(2*k+1)*L ≤ A)
    (hd : 0 ≤ δ) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hw : δ ≤ P+Q+s) (hs : A*s-L*δ ≤ b-a)
    (hx : u ≤ a-A*P+k*(L*δ)) (hy : b+A*Q-k*(L*δ) ≤ v) :
    (A/2)*s ≤ v-u := by
  have hn : 0 ≤ A := le_trans (by positivity) ha
  linarith [mul_le_mul_of_nonneg_right ha hd,mul_le_mul_of_nonneg_left hw hn,
    mul_nonneg hn hp,mul_nonneg hn hq]

namespace Trial

theorem at_gate_price (T : R.Trial) (l : L) : T.price l (R.atlas.gate l) = 0 := by
  rcases T.price_case l (R.atlas.gate l) with h|⟨f,_,_,h⟩
  · exact h
  rw [sub_self,abs_zero] at h
  exact le_antisymm h (T.price_nn ..)

theorem amp_budget (T : R.Trial) : 2*(2*(R.b:ℝ)+1)*R.lip ≤ R.amp :=
  amplification_budget T.O.one (show 0 ≤ R.lip by unfold lip; positivity)

theorem pair_noise (T : R.Trial) (W : Series T.D (levels (Fintype.card X)) R.M)
    (σ : Grid X E R.b) (x y : X) (e : E) :
    R.amp*(T.Bscore e y-T.Bscore e x)-R.lip*pdist T.D x y ≤
    T.baseScore W σ y e - T.baseScore W σ x e := by
  let P := ChannelMap.identity E
  let Z := W.array (T.reader P R.amp)
  have he := Z.score_lipschitz (W.overlap _) x y σ e
  have hi (z : X) : Z.initial z e = R.amp*T.Bscore e z := by
    change 0 + 1 * (R.amp*T.Bscore e z) = _
    ring
  rw [hi,hi] at he
  change |(T.baseScore W σ x e-R.amp*T.Bscore e x) -
    (T.baseScore W σ y e-R.amp*T.Bscore e y)| ≤ R.lip*pdist T.D x y at he
  linarith [(abs_le.mp he).2]

end Trial

namespace Catalogue.Axes

variable (U : R.Pins)

omit [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] in
theorem opposite (l : L) :
    R.atlas.head l = if A.reverse l then (R.ruler (R.plan.long l)).left
      else (R.ruler (R.plan.long l)).right := by
  change R.atlas.gate (R.atlas.rev l) = _
  have h := A.ends (R.atlas.rev l)
  dsimp only at h
  rw [A.flip,R.plan.reverse] at h
  cases hh : A.reverse l <;>
    simpa only [hh,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false] using h

include U

theorem head_price (H : R.LocalTests) (T : R.Trial)
    (hl : R.atlas.graph.src l = R.atlas.tag x) :
    pdist T.D x (R.atlas.head l) ≤ T.price l x +
      |T.Bscore (R.plan.long l) x - T.Bscore (R.plan.long l) (R.atlas.head l)| := by
  have ha : R.atlas.path x (R.atlas.head l) (.single l) :=
    ⟨hl,(R.atlas.head_tag l).symm⟩
  have hh := T.hop_price H ha (.inr (.inl (U.gate (R.atlas.rev l))))
  change pdist T.D x (R.atlas.head l) ≤ T.price l x +
    T.price (R.atlas.rev l) (R.atlas.gate (R.atlas.rev l)) + _ at hh
  rwa [T.at_gate_price,add_zero] at hh

theorem far_noise (H : R.LocalTests) (T : R.Trial)
    (W : Series T.D (levels (Fintype.card X)) R.M) (σ : Grid X E R.b) (x : X) (l : L) :
    R.amp*|T.Bscore (R.plan.long l) x - T.Bscore (R.plan.long l) (R.atlas.head l)| -
      R.lip*pdist T.D x (R.atlas.head l) ≤
    R.amp*T.length (R.plan.long l) - A.facing l T (T.baseScore W σ x (R.plan.long l)) := by
  let e := R.plan.long l
  obtain ⟨h₁,h₂⟩ := T.score_bounds H e x
  have hn : |T.baseScore W σ x e - R.amp*T.Bscore e x| ≤ R.lip*pdist T.D x (R.atlas.head l) :=
    T.noise_budget W σ (U.gate (R.atlas.rev l))
  rw [A.opposite] at hn
  rw [A.opposite,facing]
  unfold e at h₁ h₂ hn
  cases hv : A.reverse l <;> simp only [hv,Bool.false_eq_true,ite_true,ite_false] at hn ⊢
  case true =>
    rw [T.origin,sub_zero,abs_of_nonneg h₁]
    linarith [(abs_le.mp hn).1]
  change T.Bscore e x ≤ T.Bscore e (R.ruler e).right at h₂
  rw [abs_of_nonpos (sub_nonpos.mpr h₂)]
  change R.amp * -(T.Bscore e x-T.Bscore e (R.ruler e).right) - _ ≤
    R.amp*T.Bscore e (R.ruler e).right - T.baseScore W σ x e
  linarith [(abs_le.mp hn).2]

theorem far_space (hl : R.atlas.graph.src l = R.atlas.tag x) :
    (R.amp/2)*|T.Bscore (R.plan.long l) x - T.Bscore (R.plan.long l) (R.atlas.head l)| ≤
      R.amp*T.length (R.plan.long l) - A.facing l T (D.display (R.plan.long l) x) := by
  let e := R.plan.long l
  by_cases hx : 0 < A.facing l T (D.display (R.plan.long l) x)
  · have hh := A.outgoing_price D hl
      (y := R.atlas.head l) (fun _ _ _ => R.mem_forbidden.mpr
        (.inl (U.gate (R.atlas.rev l)))) hx
    have hu := head_price U H T hl
    have hL : 0 ≤ R.lip := by unfold lip; positivity
    have hδ := pdist_nn T.D x (R.atlas.head l)
    exact absorb_prices T.O.one hL T.amp_budget hδ (T.price_nn l x) le_rfl
      (by rw [add_zero]; exact hu) (A.far_noise U H T W σ x l) hh
      (by rw [mul_zero,add_zero]; exact sub_le_self _ (mul_nonneg T.O.pos.le (mul_nonneg hL hδ)))
  obtain ⟨hx₀,hx₁⟩ := T.score_bounds H e x
  obtain ⟨hv₀,hv₁⟩ := T.score_bounds H e (R.atlas.head l)
  have he : |T.Bscore e x - T.Bscore e (R.atlas.head l)| ≤ T.length e :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have ht := hx₀.trans hx₁
  linarith [mul_le_mul_of_nonneg_left he (T.amp_pos W).le,mul_nonneg (T.amp_pos W).le ht]

theorem no_extension (hl : R.atlas.graph.src l = R.atlas.tag x) :
    A.facing l T (D.display (R.plan.long l) x) < R.amp*T.length (R.plan.long l) := by
  have hg := A.far x l hl
  unfold remote at hg
  rw [R.plan.reverse] at hg
  have h : 0 < |T.Bscore (R.plan.long l) x - T.Bscore (R.plan.long l) (R.atlas.head l)| :=
    T.remote_diff H hg
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (half_pos (T.amp_pos W)) h) (A.far_space D U hl))

end Catalogue.Axes
end KiwiLean.R412.Routing.Scheme
