import KiwiLean.R404.Dec23LeadingBias
import KiwiLean.R404.Dec23PositiveRecordCore

/-! Strict positivity at every real scaling tilt using actual disjoint
reservoir products. No limit theorem can turn a point of zero limiting mass
into a positive point. The floor is obtained already on the prelimit lattice. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory

theorem leadingAtom_floor_of_actual_record_products (records:PositiveRecordInputs) (x:ℝ):
    ∃ b:ℝ,0<b ∧ ∀ᶠ n:ℕ in atTop,b≤leadingAtom n (leadingBias n x):=by
  obtain ⟨s,a,b,sp,ap,bp,records⟩:=records x
  let scale:=fun n:ℕ=>(n:ℝ)^(1/volumeExponent)
  have grow:Tendsto scale atTop atTop:=
    (tendsto_rpow_atTop (by norm_num [volumeExponent]:(0:ℝ)<1/volumeExponent)).comp tendsto_natCast_atTop_atTop
  refine ⟨(a*b)/s^(-(2:ℝ)),div_pos (mul_pos ap bp) (Real.rpow_pos_of_pos sp _),?_⟩
  filter_upwards [grow.eventually records,grow.eventually_ge_atTop s,eventually_gt_atTop (0:ℕ)] with n rec high np
  let R:=scale n
  let l:=⌊R/s⌋₊
  have rp:0<R:=Real.rpow_pos_of_pos (by exact_mod_cast np) _
  have lp:0<(l:ℝ):=Nat.cast_pos.mpr (Nat.le_floor (by
    have H:1*s≤R:=by simpa only [one_mul] using high
    simpa only [Nat.cast_one] using (le_div_iff₀ sp).mpr H))
  have card:R^volumeExponent=(n:ℝ):=by
    change ((n:ℝ)^(1/volumeExponent))^volumeExponent=_
    rw [←Real.rpow_mul (Nat.cast_nonneg _),div_mul_cancel₀ _ (by norm_num [volumeExponent]),Real.rpow_one]
  have target:⌊R^volumeExponent⌋₊=n:=by rw [card,Nat.floor_natCast]
  change ∃ (ι:Type) (S:Set Config) (Q:ReservoirPartition (siteLaw (nearCriticalProbability x R)) S clusterVolume ι) (I:Finset ι),
    a*(l:ℝ)^(-armExponent)≤∑i∈I,(siteLaw (nearCriticalProbability x R)).real (Q.record i) ∧
    ∀i∈I,siteLaw (nearCriticalProbability x R) (Q.record i)≠0 ∧ Q.exteriorMass i≤⌊R^volumeExponent⌋₊ ∧
      b/(l:ℝ)^volumeExponent≤reservoirProductMass (Q.marginal i) (⌊R^volumeExponent⌋₊-Q.exteriorMass i) at rec
  rw [target] at rec
  obtain ⟨ι,S,Q,I,hm,he⟩:=rec
  have atom:=Q.atom_lower_of_good_product_records measurable_clusterVolume n I he
  have cut:(l:ℝ)≤R/s:=Nat.floor_le (div_nonneg rp.le sp.le)
  have rpower:R^(-(2:ℝ))=(n:ℝ)^(-(96/91:ℝ)):=by
    change ((n:ℝ)^(1/volumeExponent))^(-(2:ℝ))=_
    rw [←Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num [volumeExponent]
  have prob:(a*b)/s^(-(2:ℝ))*(n:ℝ)^(-(96/91:ℝ))≤fullVolumeMass (nearCriticalProbability x R) n:=by
    calc
      (a*b)/s^(-(2:ℝ))*(n:ℝ)^(-(96/91:ℝ))=(a*b)*(R/s)^(-(2:ℝ)):=by
        rw [Real.div_rpow rp.le sp.le,rpower];ring
      _ ≤ (a*b)*(l:ℝ)^(-(2:ℝ)):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos lp cut (by norm_num)) (mul_pos ap bp).le
      _ = (b/(l:ℝ)^volumeExponent)*(a*(l:ℝ)^(-armExponent)):=by
        rw [←show -armExponent-volumeExponent= -(2:ℝ) by norm_num [armExponent,volumeExponent],Real.rpow_sub lp]
        ring
      _ ≤ (b/(l:ℝ)^volumeExponent)*(∑i∈I,(siteLaw (nearCriticalProbability x R)).real (Q.record i)):=mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _:=atom
  have eq:nearCriticalProbability x R=leadingBias n x:=by
    apply Subtype.ext
    have e:R^(-(3/4:ℝ))=(n:ℝ)^(-(36/91:ℝ)):=by
      change ((n:ℝ)^(1/volumeExponent))^(-(3/4:ℝ))=_
      rw [←Real.rpow_mul (Nat.cast_nonneg _)];norm_num [volumeExponent]
    change max 0 (min 1 (1/2+x*R^(-(3/4:ℝ))))=_
    rw [e];rfl
  rw [eq,Real.rpow_neg (Nat.cast_nonneg _),←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr np) _)] at prob
  simpa only [leadingAtom,mul_comm] using prob

#print axioms leadingAtom_floor_of_actual_record_products
end KiwiLean.R404.Triangular.RecordCross
end
