import KiwiLean.R404.Dec25CorridorCenterColors
import KiwiLean.R404.RingWiredExterior
import Mathlib.Analysis.SpecificLimits.Basic

/-! No separated-bank hypothesis is legitimate for two genuinely overlapping
terminal windows. If the overlap contains growingly many sites, the missing
walk instead costs the exact all-opposite Bernoulli cylinder, even when
the other panel reads depend on every site of the overlap. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Corridor Set MeasureTheory Filter
open scoped Topology Classical

theorem overlapping_banks {p:Set.Icc (0:ℝ) 1} (half:(p:ℝ)=1/2)
    (D P Q : Set Site) (b:Bool) (F:Finset Site) (sub:∀x∈F,x∈D ∧ x∈P ∧ x∈Q) :
    (siteLaw p).real {u|¬across (D∩{z|u z=b}) P Q} ≤ (1/2:ℝ)^F.card := by
  rw [←centerFiber_half p half F (fun _=>!b)]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro u no
  change F.restrict u = (fun _ : F => ! b)
  funext i
  have good:=sub i.val i.property
  have miss:u i.val≠b:=fun e=>no ⟨_,good.2.1,_,good.2.2,Walk.refl ⟨good.1,e⟩⟩
  change u i.val = !b
  cases b <;> cases v:u i.val <;> simp_all

theorem overlap_eventually_true {p:Set.Icc (0:ℝ) 1} (half:(p:ℝ)=1/2)
    (D P Q : ℕ→Set Site)(b:Bool)(F:ℕ→Finset Site)
    (sub:∀n,∀x∈F n,x∈D n ∧ x∈P n ∧ x∈Q n) (many:Tendsto (fun n=>(F n).card) atTop atTop) :
    Tendsto (fun n=>(siteLaw p).real {u|¬across (D n∩{z|u z=b}) (P n) (Q n)}) atTop (𝓝 0) := by
  apply squeeze_zero (fun _=>measureReal_nonneg) (fun n=>overlapping_banks half _ _ _ _ _ (sub n))
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).comp many

#print axioms overlapping_banks
#print axioms overlap_eventually_true
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
