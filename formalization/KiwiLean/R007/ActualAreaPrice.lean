import KiwiLean.R007.MarkFiberMass
import KiwiLean.R007.FiberBallotMass
import KiwiLean.R007.SideGaussianTails
import KiwiLean.R007.BlockInversion
/-! An actual Bernoulli-tilted area-and-conjugate-good probability is
bounded below by two specified *lattice* charge atoms, at any fixed
side. Polynomial positivity subsequently follows from the one-wing
local theorem. No asymptotic formula for the partition function. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory ProbabilityTheory Finset Set BlockFourier
open scoped ENNReal

theorem fiber_conjugate_price (q:Tilt) (n d:ℕ):
    (pairLaw q d).real (sizeFiber n d)≤(1+(n:ℝ))*(pairLaw q d).real (eventAt n d Prior) := by
  let μ:=pairLaw q d
  let all:Fiber n d→Prop:=fun _=>True
  have E:eventAt n d all=sizeFiber n d:=by
    ext x;constructor
    · rintro ⟨v,rfl⟩;exact v.val.property
    · intro h;exact ⟨⟨⟨x,h⟩,trivial⟩,rfl⟩
  have ce:{v:Fiber n d // all v}≃AFiber n d:=⟨Subtype.val,fun x=>⟨x,trivial⟩,fun _=>rfl,fun _=>rfl⟩
  rw [←E,eventAt_mass,eventAt_mass,Nat.card_congr ce]
  have C: (Nat.card (AFiber n d):ℝ)≤(Nat.card {z:Fiber n d // Prior z}:ℝ)*(1+(n:ℝ)):=by
    exact_mod_cast fiber_conjugate_count n d
  nlinarith only [mul_le_mul_of_nonneg_right C (atom_positive q n d).le]

theorem wing_charge_mass (q:Tilt) (d k:ℕ):
    (wingLaw q d).real {x|arrayMass x=k}=(chargeLaw 1 (fun i:Fin d=>geomSuccess q i.val)).real {k}:=by
  change _=((blockLaw _).map (blockCharge 1)).real {k}
  rw [measureReal_def,measureReal_def,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  congr 2
  ext x
  change arrayMass x=k↔blockCharge 1 x=k
  simp [arrayMass,blockCharge,Nat.add_comm]

theorem two_atom_side_price (q:Tilt) (n d a b:ℕ) (H:d^2+a+b=n):
    let ν:=chargeLaw 1 (fun i:Fin d=>geomSuccess q i.val)
    ν.real {a}*ν.real {b}≤(1+(n:ℝ))*(pairLaw q d).real (eventAt n d Prior) := by
  intro ν
  have A: ({x|arrayMass x=a}:Set (Fin d→ℕ))×ˢ{x|arrayMass x=b}⊆sizeFiber n d:=by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change d^2+arrayMass x+arrayMass y=n
    rw [show arrayMass x=a from hx,show arrayMass y=b from hy,H]
  refine le_trans (le_of_eq ?_) ((measureReal_mono (μ:=pairLaw q d) A).trans (fiber_conjugate_price q n d))
  unfold pairLaw;rw [measureReal_prod_prod,wing_charge_mass,wing_charge_mass]

/-- Side-specific lower bound for the true event on the Boltzmann
measure on ALL integer partitions, not a surrogate model. -/
theorem actual_area_good_price (q:Tilt) (n d a b:ℕ) (H:d^2+a+b=n):
    let ν:=chargeLaw 1 (fun i:Fin d=>geomSuccess q i.val)
    (sideLaw q).real {d}*(ν.real {a}*ν.real {b}) ≤ (1+(n:ℝ))*
      (boltzLaw q).real (atArea n ∩ {u|gapTests (fun _=>0) u}) := by
  intro ν
  let E:Set DurfeeCode:= {u|u.d=d} ∩ (atArea n ∩ {u|gapTests (fun _=>0) u})
  have sub:E⊆atArea n ∩ {u|gapTests (fun _=>0) u}:=Set.inter_subset_right
  have pre:(DurfeeCode.mk d ⁻¹' E)=eventAt n d Prior:=by
    ext x; constructor
    · rintro ⟨_,ha,hp⟩;exact ⟨⟨⟨x,ha⟩,hp⟩,rfl⟩
    · rintro ⟨v,rfl⟩;exact ⟨rfl,v.val.property,v.property⟩
  have M:(boltzLaw q).real E=(sideLaw q).real {d}*(pairLaw q d).real (eventAt n d Prior):=by
    rw [sideLaw_atom,measureReal_def,boltzLaw,Measure.smul_apply,smul_eq_mul,
      boltzWeight_slice q d E (fun _ h=>h.1),atSide,Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
      pre,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_mul,ENNReal.toReal_ofReal (normalizer_pos _).le,
      ENNReal.toReal_ofReal (sideWeight_pos _ _).le,div_eq_mul_inv]
    change _=_*(((pairLaw q d) (eventAt n d Prior)).toReal)
    ring
  calc _≤(sideLaw q).real {d}*((1+(n:ℝ))*(pairLaw q d).real (eventAt n d Prior)) :=
         mul_le_mul_of_nonneg_left (two_atom_side_price q n d a b H) measureReal_nonneg
       _=(1+(n:ℝ))*(boltzLaw q).real E:=by rw [M];ring
       _≤_:=mul_le_mul_of_nonneg_left (measureReal_mono sub) (by positivity)
#print axioms actual_area_good_price
end KiwiLean.R007.Switch
