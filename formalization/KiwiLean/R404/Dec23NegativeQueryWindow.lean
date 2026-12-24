import KiwiLean.R404.Dec23FlexibleQueryWeight
import KiwiLean.R404.Dec23ReflectedCircuits
/-! Backward Russo control for every finite annulus, under the original
infinite-volume Bernoulli laws. Coordinates on the outward-from-critical
parameter interval are reflected but the tested colors remain fixed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function MeasureTheory Real Pivotal KiwiLean.R398 KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

theorem polarity_law {U:Set Site}{E:Set Config}(fin:U.Finite)(reads:Pivotal.ReadsSites U E)
    (p:Icc (0:ℝ) 1):(siteLaw p).real (KiwiLean.R398.flipColors ⁻¹' E)=(siteLaw (unitInterval.symm p)).real E:=by
  have meas:MeasurableSet E:=by
    let _:Finite U:=fin.to_subtype
    rw [reads.preimage]
    exact (Set.to_countable _).measurableSet.preimage (measurePreserving_readColors U p).measurable
  exact (measurePreserving_flipColors p).measureReal_preimage meas.nullMeasurableSet

theorem polarity_reads {U:Set Site}{E:Set Config}(reads:Pivotal.ReadsSites U E):Pivotal.ReadsSites U (KiwiLean.R398.flipColors ⁻¹' E):=by
  intro w v eq
  apply reads (KiwiLean.R398.flipColors w) (KiwiLean.R398.flipColors v)
  intro x hx
  exact congrArg Bool.not (eq x hx)

theorem creates_reads {U:Set Site}{E:Set Config}(reads:Pivotal.ReadsSites U E)(x:Site)(b:Bool):Pivotal.ReadsSites U (siteCreates E x b):=by
  intro w v agree
  have a (y:Bool):update w x y∈E ↔ update v x y∈E:=by
    apply reads
    intro z hz
    by_cases same:z=x
    · simp [same]
    · simpa only [Function.update_of_ne same] using agree z hz
  exact and_congr (a b) (not_congr (a (!b)))

def losingMass (U:Set Site)(fin:U.Finite)(E:Set Config)(p:Icc (0:ℝ) 1):ℝ:=
  letI:Fintype U:=fin.fintype
  ∑x:U,(siteLaw p).real (siteCreates E x.val false)

theorem mass_reversal {U:Set Site}{E:Set Config}(fin:U.Finite)(reads:Pivotal.ReadsSites U E)(p:Icc (0:ℝ) 1):
    physicalPositiveMass U fin (KiwiLean.R398.flipColors ⁻¹' E) p=losingMass U fin E (unitInterval.symm p):=by
  let _:Fintype U:=fin.fintype
  unfold physicalPositiveMass losingMass
  apply Finset.sum_congr rfl
  intro x _
  have substFlip (w:Config)(b:Bool):KiwiLean.R398.flipColors (update w x.val b)=update (KiwiLean.R398.flipColors w) x.val (!b):=by
    funext y
    by_cases diff:y=x.val
    · subst y;simp [KiwiLean.R398.flipColors]
    · simp [KiwiLean.R398.flipColors,Function.update_of_ne diff]
  have equal:siteCreates (KiwiLean.R398.flipColors ⁻¹' E) x.val true=KiwiLean.R398.flipColors ⁻¹' siteCreates E x.val false:=by
    ext w
    simp only [siteCreates,mem_ofPred_eq,mem_preimage,substFlip,Bool.not_false,Bool.not_true]
  rw [equal]
  exact polarity_law fin (creates_reads reads _ _) p

theorem reflected_growth {U:Set Site}(fin:U.Finite){E:Set Config}(reads:Pivotal.ReadsSites U E)
    {p:Icc (0:ℝ) 1}(cp:(critical:ℝ)≤p){C:ℝ}
    (cap:∀u:Icc (0:ℝ) 1,(u:ℝ)∈Ioo (critical:ℝ) (p:ℝ)→losingMass U fin E (unitInterval.symm u)≤C):
    (siteLaw (unitInterval.symm p)).real E≤(siteLaw critical).real E+((p:ℝ)-critical)*C:=by
  have b:=ordinary_growth_bound fin (polarity_reads reads) (p:=critical) (q:=p) cp (fun u pos=>(mass_reversal fin reads u).le.trans (cap u pos))
  have neutral:unitInterval.symm critical=critical:=by apply Subtype.ext;change 1-(1/2:ℝ)=1/2;norm_num
  simpa only [polarity_law fin reads,neutral] using b

def MirrorLower (B:ShellQuery)(p:Icc (0:ℝ) 1)(K:ℝ)(W:ShellQuery→ℝ):Prop:=
  ∀A:ShellQuery,A.rank<B.rank→∀v:Icc (0:ℝ) 1,(critical:ℝ)≤v→(v:ℝ)≤p→
    (siteLaw (unitInterval.symm v)).real A.event≤K*W A

theorem simultaneous_mirror_window (W:ShellQuery→ℝ)(nonneg:∀Q,0≤W Q){K L aperture:ℝ}(kp:0<K)(lp:0<L)(window:0<aperture)
    (base:∀Q:ShellQuery,(siteLaw critical).real Q.event≤(K/2)*W Q)
    (bulk:∀Q:ShellQuery,K*W Q<1→∀u:Icc (0:ℝ) 1,(critical:ℝ)<u→((u:ℝ)-critical)*Q.scale≤aperture→
       MirrorLower Q u K W →losingMass _ (finite_boxAround Q.center Q.outer) Q.event (unitInterval.symm u)≤L*Q.scale*W Q):
    ∃b:ℝ,0<b ∧ ∀Q:ShellQuery,∀p:Icc (0:ℝ) 1,(critical:ℝ)≤p→((p:ℝ)-critical)*Q.scale≤b→
      (siteLaw (unitInterval.symm p)).real Q.event≤K*W Q:=by
  let b:=min aperture (K/(2*L))
  have bp:0<b:=lt_min window (by positivity)
  have bounded (n:ℕ):∀Q:ShellQuery,Q.rank=n→∀p:Icc (0:ℝ) 1,(critical:ℝ)≤p→
       ((p:ℝ)-critical)*Q.scale≤b→(siteLaw (unitInterval.symm p)).real Q.event≤K*W Q:=by
    induction n using Nat.strong_induction_on with
    | h n ih=>
      intro Q rn p cp dose
      by_cases easy:1≤K*W Q
      · exact (show (siteLaw (unitInterval.symm p)).real Q.event≤1 from measureReal_le_one).trans easy
      have sc:0≤Q.scale:=Real.rpow_nonneg (Nat.cast_nonneg _) _
      have cap (u:Icc (0:ℝ) 1)(middle:(u:ℝ)∈Ioo (critical:ℝ) (p:ℝ)):
          losingMass _ (finite_boxAround Q.center Q.outer) Q.event (unitInterval.symm u)≤L*Q.scale*W Q:=by
        have ud:= (mul_le_mul_of_nonneg_right (sub_le_sub_right middle.2.le _) sc).trans dose
        apply bulk Q (lt_of_not_ge easy) u middle.1 (ud.trans (min_le_left _ _))
        intro A earlier v vc vu
        have Ao:A.outer≤Q.outer:=by by_contra! h;exact (lower_outer_rank Q A h).not_gt earlier
        have sv:A.scale≤Q.scale:=Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Ao) (by norm_num)
        apply ih A.rank (earlier.trans_eq rn) A rfl v vc
        exact (mul_le_mul (sub_le_sub_right vu _) sv (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sub_nonneg.mpr middle.1.le)).trans ud
      have growth:=reflected_growth _ Q.reader cp cap
      have pay:((p:ℝ)-critical)*Q.scale*L≤K/2:=by
        have ap:= (le_div_iff₀ (by positivity:0<2*L)).mp (dose.trans (min_le_right _ _))
        linarith only [ap]
      have times:=mul_le_mul_of_nonneg_right pay (nonneg Q)
      calc _≤(siteLaw critical).real Q.event+((p:ℝ)-critical)*(L*Q.scale*W Q):=growth
           _≤(K/2)*W Q+((p:ℝ)-critical)*(L*Q.scale*W Q):=add_le_add_left (base Q) _
           _≤K*W Q:=by nlinarith only [times]
  exact ⟨b,bp,fun Q=>bounded Q.rank Q rfl⟩

#print axioms mass_reversal
#print axioms simultaneous_mirror_window
end KiwiLean.R404.Triangular.ArmMenger
