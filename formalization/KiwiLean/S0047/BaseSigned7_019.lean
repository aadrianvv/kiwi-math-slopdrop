import KiwiLean.S0047.BaseSigned6_008
import KiwiLean.S0047.BaseSigned6_009
import KiwiLean.S0047.BaseSigned6_010
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_0684 : CodeSupport 7 [7,6,4,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0303 (by decide +kernel)
theorem bs7_0685 : CodeSupport 7 [7,6,4,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0304 (by decide +kernel)
theorem bs7_0686 : CodeSupport 7 [7,6,4,4,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0317 (by decide +kernel)
theorem bs7_0687 : CodeSupport 7 [7,6,4,4,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0318 (by decide +kernel)
theorem bs7_0688 : CodeSupport 7 [7,6,4,4,4,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0325 (by decide +kernel)
theorem bs7_0689 : CodeSupport 7 [7,6,4,4,4,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0326 (by decide +kernel)
theorem bs7_0690 : CodeSupport 7 [7,6,5,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0327 (by decide +kernel)
theorem bs7_0691 : CodeSupport 7 [7,6,5,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0328 (by decide +kernel)
theorem bs7_0692 : CodeSupport 7 [7,6,5,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0329 (by decide +kernel)
theorem bs7_0693 : CodeSupport 7 [7,6,5,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0330 (by decide +kernel)
theorem bs7_0694 : CodeSupport 7 [7,6,5,3,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0333 (by decide +kernel)
theorem bs7_0695 : CodeSupport 7 [7,6,5,3,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0334 (by decide +kernel)
theorem bs7_0696 : CodeSupport 7 [7,6,5,4,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0335 (by decide +kernel)
theorem bs7_0697 : CodeSupport 7 [7,6,5,4,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0336 (by decide +kernel)
theorem bs7_0698 : CodeSupport 7 [7,6,5,4,3,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_0699 : CodeSupport 7 [7,6,5,4,3,2,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0342 (by decide +kernel)
theorem bs7_0700 : CodeSupport 7 [7,6,5,5,3,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_0701 : CodeSupport 7 [7,6,5,5,3,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0345 (by decide +kernel)
theorem bs7_0702 : CodeSupport 7 [7,6,5,5,3,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_0703 : CodeSupport 7 [7,6,5,5,3,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0346 (by decide +kernel)
theorem bs7_0704 : CodeSupport 7 [7,6,6,5,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0353 (by decide +kernel)
theorem bs7_0705 : CodeSupport 7 [7,6,6,5,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0354 (by decide +kernel)
theorem bs7_0706 : CodeSupport 7 [7,6,6,5,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_0707 : CodeSupport 7 [7,6,6,5,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0356 (by decide +kernel)
theorem bs7_0708 : CodeSupport 7 [7,7,2,2,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0361 (by decide +kernel)
theorem bs7_0709 : CodeSupport 7 [7,7,2,2,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0362 (by decide +kernel)
theorem bs7_0710 : CodeSupport 7 [7,7,2,2,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0363 (by decide +kernel)
theorem bs7_0711 : CodeSupport 7 [7,7,2,2,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0364 (by decide +kernel)
theorem bs7_0712 : CodeSupport 7 [7,7,2,2,2,2,2,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0367 (by decide +kernel)
theorem bs7_0713 : CodeSupport 7 [7,7,2,2,2,2,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0368 (by decide +kernel)
theorem bs7_0714 : CodeSupport 7 [7,7,3,2,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0371 (by decide +kernel)
theorem bs7_0715 : CodeSupport 7 [7,7,3,2,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0372 (by decide +kernel)
theorem bs7_0716 : CodeSupport 7 [7,7,3,2,2,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0373 (by decide +kernel)
theorem bs7_0717 : CodeSupport 7 [7,7,3,2,2,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0374 (by decide +kernel)
theorem bs7_0718 : CodeSupport 7 [7,7,3,2,2,2,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0375 (by decide +kernel)
theorem bs7_0719 : CodeSupport 7 [7,7,3,2,2,2,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0376 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
