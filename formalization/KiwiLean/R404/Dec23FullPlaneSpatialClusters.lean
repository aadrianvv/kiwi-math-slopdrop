import KiwiLean.R404.TriangularArmTranslation
import KiwiLean.R404.TriangularPaths
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Finset MeasureTheory Real
open scoped ENNReal Classical BigOperators

def spatialCluster (ω:Config) (z:Site):Set Site:={x|Walk (openSites ω) z x}

theorem spatialCluster_eq_shift (ω:Config) (z:Site):
    spatialCluster ω z=(fun x:Site=>z+x) '' (originCluster (shiftConfig z ω)):=by
  ext x
  constructor
  · intro h
    refine ⟨-z+x,mem_originCluster_iff_walk.mpr ?_,by abel⟩
    have H:=h.add_left (-z) (V:=openSites (shiftConfig z ω)) (fun u hu=>by
        change ω (z+(-z+u))=true
        simpa only [←add_assoc,add_neg_cancel,zero_add] using (show ω u=true from hu))
    simpa only [neg_add_cancel] using H
  · rintro ⟨x,h,rfl⟩
    change Walk (openSites ω) z (z+x)
    simpa only [add_zero] using (mem_originCluster_iff_walk.mp h).add_left z (V:=openSites ω) (fun _ hu=>hu)

theorem spatialCluster_volume (ω:Config) (z:Site):
    (spatialCluster ω z).encard=clusterVolume (shiftConfig z ω):=by
  rw [spatialCluster_eq_shift]
  have inj:Function.Injective (fun x:Site=>z+x):=fun _ _ h=>add_left_cancel h
  exact inj.injOn.encard_image

#print axioms spatialCluster_volume
end KiwiLean.R404.Triangular.RecordCross
end
