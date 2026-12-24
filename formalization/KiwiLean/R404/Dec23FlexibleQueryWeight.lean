import KiwiLean.R404.Dec23SimultaneousAnnularWindow
/-! Allow the exponent on bounded microscopic starts to differ from
the coarse exponent on arbitrary starts, at the same dynamic rank. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function MeasureTheory Real Pivotal KiwiLean.R398.Arm
open scoped ENNReal Classical

def WeightedLowerQueries (B:ShellQuery)(p:Icc (0:ℝ) 1)(K:ℝ)(W:ShellQuery→ℝ):Prop:=
  ∀A:ShellQuery,A.rank<B.rank→∀v:Icc (0:ℝ) 1,(critical:ℝ)≤v→(v:ℝ)≤p→
    (siteLaw v).real A.event≤K*W A

theorem simultaneous_weighted_window (W:ShellQuery→ℝ)(nonneg:∀Q,0≤W Q){K L aperture:ℝ}(kp:0<K)(lp:0<L)(window:0<aperture)
    (base:∀Q:ShellQuery,(siteLaw critical).real Q.event≤(K/2)*W Q)
    (bulk:∀Q:ShellQuery,K*W Q<1→∀u:Icc (0:ℝ) 1,(critical:ℝ)<u→((u:ℝ)-critical)*Q.scale≤aperture→
       WeightedLowerQueries Q u K W →physicalPositiveMass _ (finite_boxAround Q.center Q.outer) Q.event u≤L*Q.scale*W Q):
    ∃b:ℝ,0<b ∧ ∀Q:ShellQuery,∀p:Icc (0:ℝ) 1,(critical:ℝ)≤p→((p:ℝ)-critical)*Q.scale≤b→
      (siteLaw p).real Q.event≤K*W Q:=by
  let b:=min aperture (K/(2*L))
  have bp:0<b:=lt_min window (by positivity)
  have bounded (n:ℕ):∀Q:ShellQuery,Q.rank=n→∀p:Icc (0:ℝ) 1,(critical:ℝ)≤p→
       ((p:ℝ)-critical)*Q.scale≤b→(siteLaw p).real Q.event≤K*W Q:=by
    induction n using Nat.strong_induction_on with
    | h n ih=>
      intro Q rn p cp dose
      by_cases easy:1≤K*W Q
      · exact (show (siteLaw p).real Q.event≤1 from measureReal_le_one).trans easy
      have sc:0≤Q.scale:=Real.rpow_nonneg (Nat.cast_nonneg _) _
      have cap (u:Icc (0:ℝ) 1)(middle:(u:ℝ)∈Ioo (critical:ℝ) (p:ℝ)):
          physicalPositiveMass _ (finite_boxAround Q.center Q.outer) Q.event u≤L*Q.scale*W Q:=by
        have ud:= (mul_le_mul_of_nonneg_right (sub_le_sub_right middle.2.le _) sc).trans dose
        apply bulk Q (lt_of_not_ge easy) u middle.1 (ud.trans (min_le_left _ _))
        intro A earlier v vc vu
        have Ao:A.outer≤Q.outer:=by by_contra! h;exact (lower_outer_rank Q A h).not_gt earlier
        have sv:A.scale≤Q.scale:=Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Ao) (by norm_num)
        apply ih A.rank (earlier.trans_eq rn) A rfl v vc
        exact (mul_le_mul (sub_le_sub_right vu _) sv (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sub_nonneg.mpr middle.1.le)).trans ud
      have growth:=ordinary_growth_bound _ Q.reader cp cap
      have pay:((p:ℝ)-critical)*Q.scale*L≤K/2:=by
        have ap:= (le_div_iff₀ (by positivity:0<2*L)).mp (dose.trans (min_le_right _ _))
        linarith only [ap]
      have times:=mul_le_mul_of_nonneg_right pay (nonneg Q)
      calc _≤(siteLaw critical).real Q.event+((p:ℝ)-critical)*(L*Q.scale*W Q):=growth
           _≤(K/2)*W Q+((p:ℝ)-critical)*(L*Q.scale*W Q):=add_le_add_left (base Q) _
           _≤K*W Q:=by nlinarith only [times]
  exact ⟨b,bp,fun Q=>bounded Q.rank Q rfl⟩


def phaseExponent (k r:ℕ):ℝ:=if k=2 then (if r≤3 then 5/4 else 1) else 33/16
def anchorWeight (Q:ShellQuery):ℝ:=((Q.inner:ℝ)/Q.outer)^(phaseExponent Q.whites Q.inner)
theorem anchorWeight_pos (Q:ShellQuery):0<anchorWeight Q:=Real.rpow_pos_of_pos
  (div_pos (Nat.cast_pos.mpr Q.pos) (Nat.cast_pos.mpr (Q.pos.trans_le Q.ordered))) _

#print axioms simultaneous_weighted_window
end KiwiLean.R404.Triangular.ArmMenger