import KiwiLean.S0047.BaseSigned6_012
import KiwiLean.S0047.BaseSigned6_013
import KiwiLean.S0047.BaseSigned6_014
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_0900 : CodeSupport 7 [8,6,6,4,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_0901 : CodeSupport 7 [8,6,6,4,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0441 (by decide +kernel)
theorem bs7_0902 : CodeSupport 7 [8,6,6,5,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_0903 : CodeSupport 7 [8,6,6,5,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0444 (by decide +kernel)
theorem bs7_0904 : CodeSupport 7 [8,7,1,1,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0450 (by decide +kernel)
theorem bs7_0905 : CodeSupport 7 [8,7,1,1,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0451 (by decide +kernel)
theorem bs7_0906 : CodeSupport 7 [8,7,2,1,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0452 (by decide +kernel)
theorem bs7_0907 : CodeSupport 7 [8,7,2,1,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0453 (by decide +kernel)
theorem bs7_0908 : CodeSupport 7 [8,7,2,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0454 (by decide +kernel)
theorem bs7_0909 : CodeSupport 7 [8,7,2,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0455 (by decide +kernel)
theorem bs7_0910 : CodeSupport 7 [8,7,2,2,2,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0456 (by decide +kernel)
theorem bs7_0911 : CodeSupport 7 [8,7,2,2,2,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0457 (by decide +kernel)
theorem bs7_0912 : CodeSupport 7 [8,7,2,2,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0458 (by decide +kernel)
theorem bs7_0913 : CodeSupport 7 [8,7,2,2,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0459 (by decide +kernel)
theorem bs7_0914 : CodeSupport 7 [8,7,2,2,2,2,2,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0460 (by decide +kernel)
theorem bs7_0915 : CodeSupport 7 [8,7,2,2,2,2,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0461 (by decide +kernel)
theorem bs7_0916 : CodeSupport 7 [8,7,3,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0462 (by decide +kernel)
theorem bs7_0917 : CodeSupport 7 [8,7,3,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0463 (by decide +kernel)
theorem bs7_0918 : CodeSupport 7 [8,7,3,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0464 (by decide +kernel)
theorem bs7_0919 : CodeSupport 7 [8,7,3,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0465 (by decide +kernel)
theorem bs7_0920 : CodeSupport 7 [8,7,3,2,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0466 (by decide +kernel)
theorem bs7_0921 : CodeSupport 7 [8,7,3,2,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0467 (by decide +kernel)
theorem bs7_0922 : CodeSupport 7 [8,7,4,2,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0484 (by decide +kernel)
theorem bs7_0923 : CodeSupport 7 [8,7,4,2,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0485 (by decide +kernel)
theorem bs7_0924 : CodeSupport 7 [8,7,4,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0486 (by decide +kernel)
theorem bs7_0925 : CodeSupport 7 [8,7,4,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0487 (by decide +kernel)
theorem bs7_0926 : CodeSupport 7 [8,7,4,3,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0488 (by decide +kernel)
theorem bs7_0927 : CodeSupport 7 [8,7,4,3,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0489 (by decide +kernel)
theorem bs7_0928 : CodeSupport 7 [8,7,4,4,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0497 (by decide +kernel)
theorem bs7_0929 : CodeSupport 7 [8,7,4,4,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0498 (by decide +kernel)
theorem bs7_0930 : CodeSupport 7 [8,7,5,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0502 (by decide +kernel)
theorem bs7_0931 : CodeSupport 7 [8,7,5,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0503 (by decide +kernel)
theorem bs7_0932 : CodeSupport 7 [8,7,5,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0504 (by decide +kernel)
theorem bs7_0933 : CodeSupport 7 [8,7,5,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0505 (by decide +kernel)
theorem bs7_0934 : CodeSupport 7 [8,7,5,4,2,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_0935 : CodeSupport 7 [8,7,5,4,2,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0516 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
