import KiwiLean.AuditC3
import KiwiLean.AuditC3FourTermAll
import KiwiLean.AuditC3LowTreeAll

namespace KiwiLean.AuditC3

/-- The shared potential table now has both required certificates checked in the kernel. -/
theorem checkedCertificate : Certificate :=
  ⟨concreteTable, checkedLowCertificate, checkedMediumCertificate⟩

/-- Full normalized sharp bound and equality classification without an external premise. -/
theorem sharp_ratio_kernel {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    expectedDistinct G / (Fintype.card V:ℝ) ≤ 81215/144144 ∧
      (expectedDistinct G / (Fintype.card V:ℝ) = 81215/144144 ↔
        ∃ n : ℕ, 5 ≤ n ∧ Nonempty (threeLeafCycle n ≃g G)) :=
  sharp_ratio_iff checkedCertificate G hG hn

#print axioms checkedCertificate
#print axioms sharp_ratio_kernel
end KiwiLean.AuditC3
