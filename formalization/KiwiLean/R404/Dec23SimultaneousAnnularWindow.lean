import KiwiLean.R404.Dec23SignedBoardCost
import KiwiLean.R404.Dec23DefectDyadicPrice
/-! A true two-parameter induction, not just induction on the outside
radius: the macro gate with unchanged outside radius has a strictly
larger inside cutoff. Only the *positive* site changes for the two
original, unordered annular tests are charged. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function MeasureTheory Real Pivotal KiwiLean.R398.Arm
open scoped ENNReal Classical

structure ShellQuery where
  center:Site
  whites:ℕ
  inner:ℕ
  outer:ℕ
  kind:whites=2 ∨ whites=4
  pos:0< inner
  ordered:inner≤outer

def ShellQuery.rank (Q:ShellQuery):ℕ:=Q.outer^2+(Q.outer-Q.inner)
def ShellQuery.scale (Q:ShellQuery):ℝ:=(Q.outer:ℝ)^(3/4:ℝ)
def ShellQuery.weight (Q:ShellQuery)(σ:ℝ):ℝ:=((Q.inner:ℝ)/Q.outer)^(if Q.whites=2 then (5/4:ℝ) else σ)
def ShellQuery.event (Q:ShellQuery):Set Config:=phaseEvent Q.whites Q.center Q.inner Q.outer

theorem lower_outer_rank (A B:ShellQuery)(sm:A.outer<B.outer):A.rank<B.rank:=by
  calc A.rank≤ A.outer^2+A.outer:=Nat.add_le_add_left (Nat.sub_le _ _) _
       _=A.outer*(A.outer+1):=by ring
       _<(A.outer+1)*(A.outer+1):=Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _)
       _≤B.outer*B.outer:=Nat.mul_le_mul sm sm
       _≤B.rank:=by rw [ShellQuery.rank,pow_two];omega

theorem larger_inner_rank {A B:ShellQuery}(eq:A.outer=B.outer)(sm:B.inner<A.inner):A.rank<B.rank:=by
  have ord:=A.ordered
  unfold ShellQuery.rank
  rw [eq] at ord ⊢
  omega

theorem ShellQuery.reader (Q:ShellQuery):ReadsSites (boxAround Q.center Q.outer) Q.event:=by
  intro a b agree
  exact shell_reads _ _ _ _ a b (fun y hy=>agree y hy.1)

theorem ShellQuery.weight_pos (Q:ShellQuery)(σ:ℝ):0<Q.weight σ:=
  Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr Q.pos) (Nat.cast_pos.mpr (Q.pos.trans_le Q.ordered))) _

def LowerPhaseBounds (B:ShellQuery)(p:Icc (0:ℝ) 1)(K σ:ℝ):Prop:=
  ∀A:ShellQuery,A.rank<B.rank→∀v:Icc (0:ℝ) 1,(critical:ℝ)≤v→(v:ℝ)≤p→
    (siteLaw v).real A.event≤K*A.weight σ

theorem simultaneous_annular_window {K L σ aperture:ℝ}(kp:0<K)(lp:0<L)(window:0<aperture)
    (base:∀Q:ShellQuery,(siteLaw critical).real Q.event≤(K/2)*Q.weight σ)
    (bulk:∀Q:ShellQuery,K*Q.weight σ<1→∀u:Icc (0:ℝ) 1,(critical:ℝ)<u→((u:ℝ)-critical)*Q.scale≤aperture→
       LowerPhaseBounds Q u K σ →physicalPositiveMass _ (finite_boxAround Q.center Q.outer) Q.event u≤L*Q.scale*Q.weight σ):
    ∃b:ℝ,0<b ∧ ∀Q:ShellQuery,∀p:Icc (0:ℝ) 1,(critical:ℝ)≤p→((p:ℝ)-critical)*Q.scale≤b→
      (siteLaw p).real Q.event≤K*Q.weight σ:=by
  let b:=min aperture (K/(2*L))
  have bp:0<b:=lt_min window (by positivity)
  have bounded (n:ℕ):∀Q:ShellQuery,Q.rank=n→∀p:Icc (0:ℝ) 1,(critical:ℝ)≤p→
       ((p:ℝ)-critical)*Q.scale≤b→(siteLaw p).real Q.event≤K*Q.weight σ:=by
    induction n using Nat.strong_induction_on with
    | h n ih=>
      intro Q rn p cp dose
      by_cases easy:1≤K*Q.weight σ
      · exact (show (siteLaw p).real Q.event≤1 from measureReal_le_one).trans easy
      have sc:0≤Q.scale:=Real.rpow_nonneg (Nat.cast_nonneg _) _
      have cap (u:Icc (0:ℝ) 1)(middle:(u:ℝ)∈Ioo (critical:ℝ) (p:ℝ)):
          physicalPositiveMass _ (finite_boxAround Q.center Q.outer) Q.event u≤L*Q.scale*Q.weight σ:=by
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
      have times:=mul_le_mul_of_nonneg_right pay (Q.weight_pos σ).le
      calc _≤(siteLaw critical).real Q.event+((p:ℝ)-critical)*(L*Q.scale*Q.weight σ):=growth
           _≤(K/2)*Q.weight σ+((p:ℝ)-critical)*(L*Q.scale*Q.weight σ):=add_le_add_left (base Q) _
           _≤K*Q.weight σ:=by nlinarith only [times]
  exact ⟨b,bp,fun Q=>bounded Q.rank Q rfl⟩

#print axioms lower_outer_rank
#print axioms simultaneous_annular_window
end KiwiLean.R404.Triangular.ArmMenger