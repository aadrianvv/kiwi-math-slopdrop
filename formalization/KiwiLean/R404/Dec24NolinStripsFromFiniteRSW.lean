import KiwiLean.R404.Dec24NolinPhysicalSquares
import KiwiLean.R404.Dec24NolinStripSource

/-! Nolin (2008), Theorem 2 at aspect 1606, implies the entire
two-colour below-critical-length (3.4) strip supply. The second half of
the original Nolin strip package is exactly the distinct length-product
theorem (7.13), not a new off-critical box-crossing prior. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set MeasureTheory KiwiLean.R398.Arm

def PositiveAspectRSW : Prop := ∀ e:ℝ,0<e→e<1/2→∃q:ℝ,0<q ∧
  ∀ (p:Bias)(n:ℕ),2≤n→e≤(siteLaw p).real (relaxedHorizontal 0 0 n n) →
    q≤(siteLaw p).real (relaxedHorizontal 0 0 (1606*n) n)

def LowerLengthProduct (e g η:ℝ):Prop :=
  ∀p:Bias,(p:ℝ)≠1/2→|(p:ℝ)-1/2|<η→
    g≤|(p:ℝ)-1/2| * (nolinLength e p:ℝ)^2*axialFour (nolinLength e p)

private theorem minority_below (p:Bias)(c:Bool):minority p≤(if c then p else unitInterval.symm p):=by
  unfold minority
  split_ifs with h hc
  all_goals first | exact le_rfl | (change (p:ℝ)≤1-(p:ℝ);linarith) | (change 1-(p:ℝ)≤(p:ℝ);linarith)

theorem strips_from_finite_rsw {e g η:ℝ}(ep:0<e)(eh:e<1/2)(gp:0<g)(ηp:0<η)
    (rsw:PositiveAspectRSW)(prod:LowerLengthProduct e g η):
    ∃q:ℝ,PublishedStrips e q g η:=by
  obtain ⟨q,qp,Q⟩:=rsw e ep eh
  refine ⟨q,ep,eh,qp,gp,ηp,?_,prod⟩
  intro p col n np window
  let m:=n-1
  have mp:2≤m:=by dsimp [m];omega
  have mn:m<n:=by dsimp [m];omega
  have nn:m≤n:=mn.le
  let b:=minority p
  have square:e≤(siteLaw b).real (relaxedHorizontal 0 0 m m):=by
    rcases window with pc|before
    · have be:b=critical:=by
        apply Subtype.ext
        change ((minority p:Bias):ℝ)=1/2
        unfold minority
        split_ifs with low
        · exact pc
        · change 1-(p:ℝ)=1/2;linarith
      rw [be,←core_eq mp]
      exact eh.le.trans (critical_square mp)
    · apply (lt_of_not_ge ?_).le
      intro small
      have mL:nolinLength e p≤m:=Nat.sInf_le ⟨by omega,small⟩
      have nL:n≤nolinLength e p:=by exact_mod_cast before
      omega
  have a:=Q b m mp square
  rw [←core_eq (show 2≤1606*m by omega)] at a
  let c:Bias:=if col then p else unitInterval.symm p
  have bc:b≤c:=minority_below p col
  have big:803*n≤1606*m:=by dsimp [m];omega
  have crop:core 0 0 (1606*m) m ⊆ core 0 0 (803*n) n:=
    core_subslab (by omega) le_rfl (by exact_mod_cast (show 0+803*n≤0+1606*m by omega)) nn
  rw [←core_eq (show 2≤803*n by omega)]
  exact a.trans ((measureReal_mono crop).trans ((monotone_core bc 0 0 (803*n) n).trans
    (core_lower_translate c (-1) (-1) (803*n) n)))

#print axioms strips_from_finite_rsw
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
end


