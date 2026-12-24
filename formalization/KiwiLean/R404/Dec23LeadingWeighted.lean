import KiwiLean.R404.Dec23LeadingCofinalBands
import KiwiLean.R404.WeightedWindow

/-! No higher difference estimate enters the exterior of the ranked leading
formula. One extra power of the prelimit outside bound gives every weighted
uniform error, by testing all admissible lattice biases including p=0,1. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory
open scoped ENNReal Topology

def LeadingExteriorPowers : Prop :=
  ∀H:ℝ,0≤H→∃C:ℝ,0≤C ∧ ∀n:ℕ,2≤n→∀p:Icc (0:ℝ) 1,1≤|leadingArgument n p|→
         |leadingAtom n p|≤C*(1+|leadingArgument n p|)^(-H)

def LeadingCompactLimit (F:ℝ→ℝ):Prop :=
  ∀I:Set ℝ, IsCompact I → ∀ε:ℝ,0<ε→ ∀ᶠ n:ℕ in atTop,
       ∀p:Icc (0:ℝ) 1,leadingArgument n p∈I→|leadingAtom n p-F (leadingArgument n p)|<ε

theorem leading_weighted_error {F:ℝ→ℝ} (comp:LeadingCompactLimit F) (tails:LeadingExteriorPowers)
    {H:ℝ} (H0:0≤H) {ε:ℝ} (ep:0<ε):
    ∀ᶠ n:ℕ in atTop,∀p:Icc (0:ℝ) 1,(1+|leadingArgument n p|)^H*|leadingAtom n p-F (leadingArgument n p)|≤ε:=by
  obtain ⟨C,C0,bd⟩:=tails (H+1) (by linarith)
  let A:=fun n:ℕ=>{x:ℝ|2≤n ∧ ∃p:Icc (0:ℝ) 1, leadingArgument n p=x}
  let f:=fun n:ℕ=>fun x:ℝ=>leadingAtom n (leadingBias n x)
  have eql n (np:0<n) (p:Icc (0:ℝ) 1): f n (leadingArgument n p)=leadingAtom n p:=by dsimp only [f];rw [leadingBias_argument np]
  have acc (x:ℝ):∃N:ℕ,∀n≥N,x∈A n:=by
    apply eventually_atTop.mp
    filter_upwards [eventually_ge_atTop (2:ℕ),leadingArgument_bias_eventually_eq (m:=id) (v:=fun _=>x) tendsto_id tendsto_const_nhds] with n nn eq
    exact ⟨nn,leadingBias n x,eq⟩
  have window (R e:ℝ) (ep':0<e):∃N:ℕ,∀n≥N,∀x∈A n,|x|≤R→|f n x-F x|≤e:=by
    obtain ⟨N,hN⟩:=eventually_atTop.mp (comp (Icc (-R) R) isCompact_Icc e ep')
    refine ⟨N,?_⟩
    rintro n hn x ⟨nn,p,rfl⟩ close
    rw [eql _ (by omega)]
    exact (hN n hn p (abs_le.mp close)).le
  have taper (n:ℕ) (x:ℝ) (hx:x∈A n) (h:1≤|x|):|f n x|≤C*(1+|x|)^(-(H+1)):=by
    obtain ⟨nn,p,rfl⟩:=hx
    rw [eql _ (by omega)];exact bd n nn p h
  obtain ⟨N,hN⟩:=weighted_window_of_finite_decay H C H0 C0 A f F acc window taper ε ep
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (2:ℕ)] with n nN nn p
  simpa only [eql n (by omega)] using hN n nN (leadingArgument n p) ⟨nn,p,rfl⟩

theorem leading_compact_relative {F:ℝ→ℝ} (Fc:Continuous F) (pos:∀x,0<F x) (comp:LeadingCompactLimit F)
    {I:Set ℝ} (ci:IsCompact I) {ε:ℝ} (ep:0<ε):
    ∀ᶠ n:ℕ in atTop,∀p:Icc (0:ℝ) 1,leadingArgument n p∈I→|leadingAtom n p/F (leadingArgument n p)-1|≤ε:=by
  by_cases ne:I.Nonempty
  · obtain ⟨x,hx,xmin⟩:=ci.exists_isMinOn ne Fc.continuousOn
    filter_upwards [comp I ci (ε*F x) (mul_pos ep (pos x))] with n close p hy
    let y:=leadingArgument n p
    have low:F x≤F y:=xmin hy
    rw [←div_self (pos y).ne',←sub_div,abs_div,abs_of_pos (pos y)]
    exact (div_le_iff₀ (pos y)).mpr ((close p hy).le.trans (mul_le_mul_of_nonneg_left low ep.le))
  · exact Eventually.of_forall (fun _ _ hp=>False.elim (ne ⟨_,hp⟩))

#print axioms leading_weighted_error
#print axioms leading_compact_relative
end KiwiLean.R404.Triangular.RecordCross
end
