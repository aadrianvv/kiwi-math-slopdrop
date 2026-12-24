import KiwiLean.S0047.BaseSigned5_003
import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.BaseSigned5_005
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs6_0576 : CodeSupport 6 [9,3,3,2,2,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0117 (by decide +kernel)
theorem bs6_0577 : CodeSupport 6 [9,3,3,2,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0118 (by decide +kernel)
theorem bs6_0578 : CodeSupport 6 [9,3,3,3,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0121 (by decide +kernel)
theorem bs6_0579 : CodeSupport 6 [9,3,3,3,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0122 (by decide +kernel)
theorem bs6_0580 : CodeSupport 6 [9,3,3,3,2,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0123 (by decide +kernel)
theorem bs6_0581 : CodeSupport 6 [9,3,3,3,3] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0125 (by decide +kernel)
theorem bs6_0582 : CodeSupport 6 [9,4,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0148 (by decide +kernel)
theorem bs6_0583 : CodeSupport 6 [9,4,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0149 (by decide +kernel)
theorem bs6_0584 : CodeSupport 6 [9,4,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0150 (by decide +kernel)
theorem bs6_0585 : CodeSupport 6 [9,4,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0151 (by decide +kernel)
theorem bs6_0586 : CodeSupport 6 [9,4,2,2,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0152 (by decide +kernel)
theorem bs6_0587 : CodeSupport 6 [9,4,2,2,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0153 (by decide +kernel)
theorem bs6_0588 : CodeSupport 6 [9,4,2,2,2,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0154 (by decide +kernel)
theorem bs6_0589 : CodeSupport 6 [9,4,2,2,2,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0155 (by decide +kernel)
theorem bs6_0590 : CodeSupport 6 [9,4,3,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0158 (by decide +kernel)
theorem bs6_0591 : CodeSupport 6 [9,4,3,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0159 (by decide +kernel)
theorem bs6_0592 : CodeSupport 6 [9,4,3,3,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0163 (by decide +kernel)
theorem bs6_0593 : CodeSupport 6 [9,4,3,3,2] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0165 (by decide +kernel)
theorem bs6_0594 : CodeSupport 6 [9,4,4,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0166 (by decide +kernel)
theorem bs6_0595 : CodeSupport 6 [9,4,4,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0167 (by decide +kernel)
theorem bs6_0596 : CodeSupport 6 [9,4,4,3,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0171 (by decide +kernel)
theorem bs6_0597 : CodeSupport 6 [9,5,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0176 (by decide +kernel)
theorem bs6_0598 : CodeSupport 6 [9,5,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0177 (by decide +kernel)
theorem bs6_0599 : CodeSupport 6 [9,5,2,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0178 (by decide +kernel)
theorem bs6_0600 : CodeSupport 6 [9,5,2,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0179 (by decide +kernel)
theorem bs6_0601 : CodeSupport 6 [9,5,2,2,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0180 (by decide +kernel)
theorem bs6_0602 : CodeSupport 6 [9,5,2,2,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0181 (by decide +kernel)
theorem bs6_0603 : CodeSupport 6 [9,5,2,2,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs6_0604 : CodeSupport 6 [9,5,2,2,2,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0183 (by decide +kernel)
theorem bs6_0605 : CodeSupport 6 [9,5,3,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0184 (by decide +kernel)
theorem bs6_0606 : CodeSupport 6 [9,5,3,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0185 (by decide +kernel)
theorem bs6_0607 : CodeSupport 6 [9,5,4,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0190 (by decide +kernel)
theorem bs6_0608 : CodeSupport 6 [9,5,5,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0191 (by decide +kernel)
theorem bs6_0609 : CodeSupport 6 [9,6,1,1,1,1,1,1] true :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0193 (by decide +kernel)
theorem bs6_0610 : CodeSupport 6 [9,6,1,1,1,1,1,1] false :=
  horizontalCode (m:=5) (by decide +kernel) bs5_0194 (by decide +kernel)
theorem bs6_0611 : CodeSupport 6 [9,6,2,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
