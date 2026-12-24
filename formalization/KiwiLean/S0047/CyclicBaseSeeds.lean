import KiwiLean.S0047.CyclicBaseBasicSeeds
import KiwiLean.S0047.CyclicBaseKernel

namespace KiwiLean.S0047.BaseCert
open OAI.Saxl Cut
noncomputable section

theorem kernelCode {m j : ℕ} {v : List ℕ} (valid : validCode (tri m) v=true)
    (ok : kernelFits m j (readRow v) (readRow v)=true) :
    ∀p,CodeSupport m v p := by
  intro p
  refine ⟨valid,?_⟩
  intro μ V a
  exact kernel_of_checked a (point_between V _) ok p

#print axioms kernelCode
end
end KiwiLean.S0047.BaseCert
