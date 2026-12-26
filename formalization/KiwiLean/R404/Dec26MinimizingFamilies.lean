import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! A choice of closest enclosing boundary can be transported without
assuming that the minimizer is unique. This is a setwise Hausdorff
statement including empty sets/infinite distances, not an unproved
identification with a parametrized curve metric. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Metric Set
open scoped ENNReal

theorem hausdorffEDist_image_similarity {X Y:Type*}
    [PseudoEMetricSpace X][PseudoEMetricSpace Y] (f:X→Y)
    {s:ℝ≥0∞}(unit:IsUnit s)(sim:∀x y,edist (f x) (f y)=s*edist x y)
    (A B:Set X):hausdorffEDist (f '' A) (f '' B)=s*hausdorffEDist A B:=by
  let scale:=ENNReal.mulLeftOrderIso s unit
  have point (x:X)(U:Set X):infEDist (f x) (f '' U)=scale (infEDist x U):=by
    simp only [infEDist,iInf_image,sim,OrderIso.map_iInf]
    rfl
  change _=scale (hausdorffEDist A B)
  simp only [hausdorffEDist_def,iSup_image,point,OrderIso.map_sup,OrderIso.map_iSup]

theorem transports_closest_boundary {X Y I J:Type*}
    [PseudoEMetricSpace X][PseudoEMetricSpace Y] (f:X→Y)
    {s:ℝ≥0∞}(unit:IsUnit s)(sim:∀x y,edist (f x) (f y)=s*edist x y)
    (e:I≃J)(admissible:Set I)(admissible':Set J)
    (allowed:∀i,i∈admissible↔e i∈admissible')
    (D:Set X)(boundary:I→Set X)(boundary':J→Set Y)
    (edge:∀i,boundary' (e i)=f '' boundary i)(i:I) :
    (i∈admissible ∧ ∀k∈admissible,hausdorffEDist (boundary i) D≤hausdorffEDist (boundary k) D) ↔
    (e i∈admissible' ∧ ∀k∈admissible',hausdorffEDist (boundary' (e i)) (f '' D)
      ≤hausdorffEDist (boundary' k) (f '' D)):=by
  let scale:=ENNReal.mulLeftOrderIso s unit
  have price (k:I):hausdorffEDist (boundary' (e k)) (f '' D)=scale (hausdorffEDist (boundary k) D):=by
    rw [edge];exact hausdorffEDist_image_similarity f unit sim _ _
  constructor
  · rintro ⟨inc,least⟩;refine ⟨(allowed i).mp inc,?_⟩
    intro k hk;obtain ⟨a,rfl⟩:=e.surjective k
    rw [price,price]
    exact scale.monotone (least a ((allowed a).mpr hk))
  rintro ⟨inc,least⟩;refine ⟨(allowed i).mpr inc,?_⟩
  intro k hk
  have h:=least (e k) ((allowed k).mp hk)
  rw [price,price] at h
  exact scale.le_iff_le.mp h

#print axioms hausdorffEDist_image_similarity
#print axioms transports_closest_boundary
end KiwiLean.R404.GPSRoom
end
