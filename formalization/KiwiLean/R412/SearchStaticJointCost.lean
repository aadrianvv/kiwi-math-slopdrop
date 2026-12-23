import KiwiLean.R412.SearchStaticJointMachine
import KiwiLean.R412.SearchMetadataPageFields
import KiwiLean.R412.SearchStaticWordBudgets
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter BitWork SparseMeter
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] (H:Diagram V E)
theorem jointWriter_paid : ∃k:ℕ,∀(a:PriceCase h (fixedNamePower h)) (s:a.z.2.key.Script) (ok:HostPass H a.z.2.key),
    (jointWriter H a s ok a.d rfl).2≤(a.n+2)^k := by
  obtain ⟨j,J⟩:=PriceCase.put_polynomial H h (fixedNamePower h)
  let n:=Growing.source (id:ℕ→ℕ)
  obtain ⟨m,M⟩:=@PriceCase.all_word_work h (fixedNamePower h)
  obtain ⟨k,K⟩:=((n+2)^j+(n+2)^m+3).bound
  refine ⟨k,fun a s ok=>?_⟩;rw [jointWriter_fee]
  exact (Nat.add_le_add_right (Nat.add_le_add (J a s ok a.d rfl) (M a)) 3).trans (K a.n)
theorem bareCode_polynomial (h:ℕ) : ∃k,∀(n:ℕ)(bits:List Bool)(L:SourceLaws n bits)(len:bits.length=n^2)
    (hn:2≤n)(con:(sourceGraph n bits L).Connected),(bareCode H h n bits L len hn con).2≤(n+2)^k := by
  obtain ⟨j,J⟩:=jointWriter_paid (h:=h) H
  exact printFields_fee H (jointWriter H) j J
#print axioms bareCode_polynomial
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
