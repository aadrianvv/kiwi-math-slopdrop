import KiwiLean.R404.DriveArcFresh
import KiwiLean.R404.DriveArcMean

/-! Exact interior resampling with any weight determined by the
exposed colors outside the final component of the observer. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {V W B : Set Site} {ω ν : Config}

def Exterior (V W : Set Site) (f : Config → ℝ) : Prop :=
  ∀ ω ν, (∀ x ∈ V, x ∉ region V W ω → ω x = ν x) → f ω = f ν

theorem Exterior.locality {f : Config → ℝ} (ext : Exterior V W f) : Reads V f :=
  fun ω ν same => ext ω ν fun x m _ => same x m

theorem Exterior.cell {f : Config → ℝ} (ext : Exterior V W f) (B : Set Site) :
    Reads Bᶜ ({ω | region V W ω = B}.indicator f) := by
  intro ω ν he
  have eq := region_fresh V W B ω ν he
  by_cases mem : ω ∈ {ω | region V W ω = B}
  · rw [indicator_of_mem mem,indicator_of_mem (eq.mp mem)]
    change region V W ω = B at mem
    exact ext ω ν (fun x _ m => he x (show x ∉ B by rwa [← mem]))
  rw [indicator_of_notMem mem,indicator_of_notMem (mt eq.mpr mem)]

theorem exterior_product {f g : Config → ℝ}
    (fm : Measurable f) (gm : Measurable g) (fout : Reads Bᶜ f) (gin : Reads B g) :
    (∫ ω, f ω * g ω ∂crit) = (∫ ω, f ω ∂crit) * (∫ ω, g ω ∂crit) := by
  have mp := refresh_preserves B
  have move := integral_map (f:=fun ω => f ω * g ω) mp.measurable.aemeasurable
    (by rw [mp.map_eq];exact (fm.mul gm).aestronglyMeasurable)
  rw [mp.map_eq] at move
  have same (ω ν : Config) : f (refresh B ω ν) * g (refresh B ω ν) = f ω * g ν := by
    rw [fout _ ω (fun _ hx => refresh_out hx _ _),gin _ ν (fun _ hx => refresh_in hx _ _)]
  rw [move]
  simp_rw [same]
  rw [integral_prod_mul]

theorem restart (fin : V.Finite) {f : Config → ℝ} (ext : Exterior V W f)
    (g : Set Site → Config → ℝ) (read : ∀ B, Reads B (g B)) :
    (∫ ω, f ω * g (region V W ω) ω ∂crit) =
      ∫ ω, f ω * (∫ ν, g (region V W ω) ν ∂crit) ∂crit := by
  let s := fin.powerset.toFinset
  let X := fun B => {ω | region V W ω = B}.indicator f
  let h := fun B (_ : Config) => ∫ ν, g B ν ∂crit
  have localX (B) : Reads V (X B) := by
    intro ω ν he
    simp only [X,indicator,mem_ofPred_eq,region_local (W:=W) ω ν he,ext.locality ω ν he]
    rfl
  have sub (B) (m : B ∈ s) : B ⊆ V := fin.powerset.mem_toFinset.mp m
  have split (p : Set Site → Config → ℝ) (ω) :
      f ω * p (region V W ω) ω = ∑ B ∈ s, X B ω * p B ω := by
    rw [Finset.sum_eq_single (region V W ω)]
    · simp [X]
    · intro B _ ne
      simp [X,Ne.symm ne]
    intro no
    exact (no (fin.powerset.mem_toFinset.mpr (inside V W ω))).elim
  have prod (B) (m : B ∈ s) : Reads V (fun ω => X B ω * g B ω) :=
    fun ω ν he => congrArg₂ (· * ·) (localX B ω ν he) (read B ω ν fun _ hx => he _ (sub B m hx))
  change _ = ∫ ω, f ω * h (region V W ω) ω ∂crit
  simp_rw [split g,split h]
  rw [integral_finsetSum _ (fun B m => (prod B m).integrable fin),
    integral_finsetSum _ (fun B _ => ((localX B).integrable fin).mul_const _)]
  refine Finset.sum_congr rfl fun B m => ?_
  rw [integral_mul_const]
  exact exterior_product (finite_local_measurable fin (localX B))
    (finite_local_measurable (fin.subset (sub B m)) (read B)) (ext.cell B) (read B)

#print axioms restart

end Shadow

end
end KiwiLean.R404.Triangular.Drive
