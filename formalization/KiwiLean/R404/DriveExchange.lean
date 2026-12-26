import KiwiLean.R404.DriveCellInput

/-! Replacing one cell by a fresh copy. The external sample is
unspecified and can later determine which test to use in this cell. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

namespace Exchange
open ProbabilityTheory KiwiLean.R404.GPSRoom
variable {A B : Set Sheets} {a : Sheets}

instance prob : IsProbabilityMeasure independent := by
  unfold independent
  infer_instance

def plug (c : Site) (a : Sheets) (ω : Config) : Sheets :=
  fun i => if i = c then ω else a i

theorem preserving (c : Site) :
    MeasurePreserving (fun p : Sheets × Config => plug c p.1 p.2)
      (independent.prod crit) independent := by
  let U := ({c}ᶜ : Set Site)
  let V := ({c} : Set Site)
  let left := fun a : Sheets => fun x : U => a x.val
  let right := fun a : Sheets => fun x : V => a x.val
  let ev := fun a : Sheets => a c
  let recover := fun p : (U → Config) × Config =>
    fun x => if h : x = c then p.2 else p.1 ⟨x,h⟩
  have l : Measurable left := Measurable.of_eval fun _ => measurable_pi_apply _
  have r : Measurable ev := measurable_pi_apply _
  have m : Measurable recover := by
    refine Measurable.of_eval fun x => ?_
    by_cases h : x = c
    · simp only [recover,dite_eq_left h]
      exact measurable_snd
    simp only [recover,dite_eq_right h]
    exact (measurable_pi_apply _).comp measurable_fst
  have iid : iIndepFun (fun (x : Site) (a : Sheets) => a x) independent :=
    iIndepFun_infinitePi (P:=fun _ : Site => crit) (X:=fun _ => id) (fun _ => measurable_id)
  have both : IndepFun left right independent :=
    iIndepFun.indepFun_set U V disjoint_compl_left iid (fun _ => measurable_pi_apply _)
  have pair : IndepFun left ev independent :=
    both.comp measurable_id (measurable_pi_apply (⟨c,rfl⟩ : V))
  have law : independent.map ev = crit :=
    Measure.infinitePi_map_eval (fun _ : Site => crit) c
  have eq : recover ∘ (fun a : Sheets => (left a,ev a)) = id := by
    funext a x
    by_cases h : x = c <;> simp [recover,left,ev,h]
  have result : MeasurePreserving (recover ∘ Prod.map left (id : Config → Config))
      (independent.prod crit) independent := by
    refine ⟨m.comp (l.prodMap measurable_id),?_⟩
    rw [← Measure.map_map m (l.prodMap measurable_id),
      ← Measure.map_prod_map _ _ l measurable_id,Measure.map_id,← law,
      ← pair.map_prod_eq_prod_map_map l.aemeasurable r.aemeasurable,
      Measure.map_map m (l.prodMk r),eq,Measure.map_id]
  have same : (fun p : Sheets × Config => plug c p.1 p.2) = recover ∘ Prod.map left id := by
    funext p x
    by_cases h : x = c <;> simp [plug,recover,left,h]
  rwa [same]

#print axioms preserving

end Exchange

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
