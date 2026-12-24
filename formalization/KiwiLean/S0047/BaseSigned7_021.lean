import KiwiLean.S0047.BaseSigned6_000
import KiwiLean.S0047.BaseSigned6_001
import KiwiLean.S0047.BaseSigned6_002
import KiwiLean.S0047.BaseSigned6_012
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_0756 : CodeSupport 7 [7,7,7,5,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_0757 : CodeSupport 7 [7,7,7,5,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0448 (by decide +kernel)
theorem bs7_0758 : CodeSupport 7 [7,7,7,5,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_0759 : CodeSupport 7 [7,7,7,5,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0449 (by decide +kernel)
theorem bs7_0760 : CodeSupport 7 [8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0000 (by decide +kernel)
theorem bs7_0761 : CodeSupport 7 [8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0001 (by decide +kernel)
theorem bs7_0762 : CodeSupport 7 [8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0018 (by decide +kernel)
theorem bs7_0763 : CodeSupport 7 [8,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0019 (by decide +kernel)
theorem bs7_0764 : CodeSupport 7 [8,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0020 (by decide +kernel)
theorem bs7_0765 : CodeSupport 7 [8,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0021 (by decide +kernel)
theorem bs7_0766 : CodeSupport 7 [8,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0022 (by decide +kernel)
theorem bs7_0767 : CodeSupport 7 [8,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0023 (by decide +kernel)
theorem bs7_0768 : CodeSupport 7 [8,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0024 (by decide +kernel)
theorem bs7_0769 : CodeSupport 7 [8,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0025 (by decide +kernel)
theorem bs7_0770 : CodeSupport 7 [8,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0026 (by decide +kernel)
theorem bs7_0771 : CodeSupport 7 [8,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0027 (by decide +kernel)
theorem bs7_0772 : CodeSupport 7 [8,2,2,2,2,2,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0028 (by decide +kernel)
theorem bs7_0773 : CodeSupport 7 [8,2,2,2,2,2,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0029 (by decide +kernel)
theorem bs7_0774 : CodeSupport 7 [8,2,2,2,2,2,2,2,2,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0032 (by decide +kernel)
theorem bs7_0775 : CodeSupport 7 [8,2,2,2,2,2,2,2,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0033 (by decide +kernel)
theorem bs7_0776 : CodeSupport 7 [8,2,2,2,2,2,2,2,2,2,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0034 (by decide +kernel)
theorem bs7_0777 : CodeSupport 7 [8,2,2,2,2,2,2,2,2,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0035 (by decide +kernel)
theorem bs7_0778 : CodeSupport 7 [8,2,2,2,2,2,2,2,2,2,2] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0036 (by decide +kernel)
theorem bs7_0779 : CodeSupport 7 [8,2,2,2,2,2,2,2,2,2,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0037 (by decide +kernel)
theorem bs7_0780 : CodeSupport 7 [8,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0074 (by decide +kernel)
theorem bs7_0781 : CodeSupport 7 [8,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0075 (by decide +kernel)
theorem bs7_0782 : CodeSupport 7 [8,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0076 (by decide +kernel)
theorem bs7_0783 : CodeSupport 7 [8,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0077 (by decide +kernel)
theorem bs7_0784 : CodeSupport 7 [8,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0080 (by decide +kernel)
theorem bs7_0785 : CodeSupport 7 [8,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0081 (by decide +kernel)
theorem bs7_0786 : CodeSupport 7 [8,3,2,2,2,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0082 (by decide +kernel)
theorem bs7_0787 : CodeSupport 7 [8,3,2,2,2,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0083 (by decide +kernel)
theorem bs7_0788 : CodeSupport 7 [8,3,2,2,2,2,2,2,2,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0088 (by decide +kernel)
theorem bs7_0789 : CodeSupport 7 [8,3,2,2,2,2,2,2,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0089 (by decide +kernel)
theorem bs7_0790 : CodeSupport 7 [8,3,2,2,2,2,2,2,2,2,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0090 (by decide +kernel)
theorem bs7_0791 : CodeSupport 7 [8,3,2,2,2,2,2,2,2,2,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0091 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
