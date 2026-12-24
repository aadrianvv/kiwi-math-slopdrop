import KiwiLean.R404.Dec23CriticalCardinalRows
import KiwiLean.R404.TriangularDyadicDecomposition

/-! No averaged mass, weak convergence, nearcritical polychromatic-arm input
or local-limit input: the actual n-th critical probability has the sharp
polynomial lower power at *every* sufficiently large integer n. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter MeasureTheory ProbabilityTheory Finset Real RectPivotal KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory

theorem critical_cardinality_pointwise_floor_from_disk {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃ b:ℝ,0<b ∧ ∀ᶠ n:ℕ in atTop,b*(n:ℝ)^(-(96/91:ℝ))≤fullVolumeMass critical n := by
  obtain ⟨s,a,b,sp,ap,bp,records⟩:=critical_positive_record_atoms_from_disk hc lim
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
  change ∃ (ι:Type) (S:Set Config) (Q:ReservoirPartition (siteLaw critical) S clusterVolume ι) (I:Finset ι),
    a*(l:ℝ)^(-armExponent)≤∑i∈I,(siteLaw critical).real (Q.record i) ∧
    ∀i∈I,siteLaw critical (Q.record i)≠0 ∧ Q.exteriorMass i≤⌊R^volumeExponent⌋₊ ∧
      b/(l:ℝ)^volumeExponent≤reservoirProductMass (Q.marginal i) (⌊R^volumeExponent⌋₊-Q.exteriorMass i) at rec
  rw [target] at rec
  obtain ⟨ι,S,Q,I,hm,he⟩:=rec
  have atom:=Q.atom_lower_of_good_product_records measurable_clusterVolume n I he
  have cut:(l:ℝ)≤R/s:=Nat.floor_le (div_nonneg rp.le sp.le)
  have rpower:R^(-(2:ℝ))=(n:ℝ)^(-(96/91:ℝ)):=by
    change ((n:ℝ)^(1/volumeExponent))^(-(2:ℝ))=_
    rw [←Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num [volumeExponent]
  calc
    (a*b)/s^(-(2:ℝ))*(n:ℝ)^(-(96/91:ℝ))=(a*b)*(R/s)^(-(2:ℝ)):=by
      rw [Real.div_rpow rp.le sp.le,rpower];ring
    _ ≤ (a*b)*(l:ℝ)^(-(2:ℝ)):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos lp cut (by norm_num)) (mul_pos ap bp).le
    _ = (b/(l:ℝ)^volumeExponent)*(a*(l:ℝ)^(-armExponent)):=by
      rw [←show -armExponent-volumeExponent= -(2:ℝ) by norm_num [armExponent,volumeExponent],Real.rpow_sub lp]
      ring
    _ ≤ (b/(l:ℝ)^volumeExponent)*(∑i∈I,(siteLaw critical).real (Q.record i)):=mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ _:=atom

#print axioms critical_cardinality_pointwise_floor_from_disk
end KiwiLean.R404.Triangular.RecordCross
end
