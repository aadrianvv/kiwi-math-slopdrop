import KiwiLean.R412.SearchMetadataPageWriter
import KiwiLean.R412.SearchStaticFieldStream
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter BitWork SparseMeter
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] (H:Diagram V E)
abbrev JointField (h:ℕ) : FieldMode.{1} h := fun _ z s=>PageMeta H z s×List RawLine
def jointWriter : FieldPut H (JointField H h) := fun a s ok width ew=>
  let imageV:=a.put H s ok width ew
  let rhs:=acceptedLP a.rows a.o a.z a.w a.t a.base a.colour width (ew.symm ▸ a.caps) a.hits
  ((imageV.1,rhs.1),imageV.2+rhs.2+3)
theorem jointWriter_image (a:PriceCase h (fixedNamePower h)) (s:a.z.2.key.Script) (ok:HostPass H a.z.2.key) :
    (jointWriter H a s ok a.d rfl).1=((a.put H s ok a.d rfl).1,a.charge.1) := rfl
theorem jointWriter_fee (a:PriceCase h (fixedNamePower h)) (s:a.z.2.key.Script) (ok:HostPass H a.z.2.key) :
    (jointWriter H a s ok a.d rfl).2=(a.put H s ok a.d rfl).2+a.charge.2+3 := rfl
def bareCode (h n:ℕ) (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2) (hn:2≤n) (con:(sourceGraph n bits L).Connected) :=
  printFields H (jointWriter (h:=h) H) bits L len hn con
#print axioms jointWriter_image
#print axioms bareCode
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
