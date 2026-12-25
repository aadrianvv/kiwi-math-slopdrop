import KiwiLean.S0047.BaseSigned6_020
import KiwiLean.S0047.BaseSigned6_021
import KiwiLean.S0047.BaseSigned6_022
import KiwiLean.S0047.BaseSigned6_023
import KiwiLean.S0047.BaseSigned6_024
import KiwiLean.S0047.CyclicBaseBasicSeeds
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem bs7_2016 : CodeSupport 7 [17,5,5,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2017 : CodeSupport 7 [17,5,5,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0845 (by decide +kernel)
theorem bs7_2018 : CodeSupport 7 [17,10,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2019 : CodeSupport 7 [17,10,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0860 (by decide +kernel)
theorem bs7_2020 : CodeSupport 7 [18,1,1,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0747 (by decide +kernel)
theorem bs7_2021 : CodeSupport 7 [18,1,1,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0748 (by decide +kernel)
theorem bs7_2022 : CodeSupport 7 [18,2,1,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0787 (by decide +kernel)
theorem bs7_2023 : CodeSupport 7 [18,2,1,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0788 (by decide +kernel)
theorem bs7_2024 : CodeSupport 7 [18,2,2,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0789 (by decide +kernel)
theorem bs7_2025 : CodeSupport 7 [18,2,2,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0790 (by decide +kernel)
theorem bs7_2026 : CodeSupport 7 [18,3,1,1,1,1,1,1,1] true :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0814 (by decide +kernel)
theorem bs7_2027 : CodeSupport 7 [18,3,1,1,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0815 (by decide +kernel)
theorem bs7_2028 : CodeSupport 7 [18,3,3,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2029 : CodeSupport 7 [18,3,3,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0822 (by decide +kernel)
theorem bs7_2030 : CodeSupport 7 [18,4,2,1,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2031 : CodeSupport 7 [18,4,2,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0834 (by decide +kernel)
theorem bs7_2032 : CodeSupport 7 [18,4,3,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2033 : CodeSupport 7 [18,4,3,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0839 (by decide +kernel)
theorem bs7_2034 : CodeSupport 7 [18,5,1,1,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2035 : CodeSupport 7 [18,5,1,1,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0847 (by decide +kernel)
theorem bs7_2036 : CodeSupport 7 [18,5,2,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2037 : CodeSupport 7 [18,5,2,1,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0849 (by decide +kernel)
theorem bs7_2038 : CodeSupport 7 [18,5,3,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2039 : CodeSupport 7 [18,5,3,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0853 (by decide +kernel)
theorem bs7_2040 : CodeSupport 7 [18,5,5] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2041 : CodeSupport 7 [18,5,5] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0845 (by decide +kernel)
theorem bs7_2042 : CodeSupport 7 [18,6,2,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2043 : CodeSupport 7 [18,6,2,1,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0859 (by decide +kernel)
theorem bs7_2044 : CodeSupport 7 [18,6,3,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2045 : CodeSupport 7 [18,6,3,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0860 (by decide +kernel)
theorem bs7_2046 : CodeSupport 7 [18,7,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2047 : CodeSupport 7 [18,7,2,1] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0864 (by decide +kernel)
theorem bs7_2048 : CodeSupport 7 [18,7,3] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2049 : CodeSupport 7 [18,7,3] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0860 (by decide +kernel)
theorem bs7_2050 : CodeSupport 7 [18,8,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)
theorem bs7_2051 : CodeSupport 7 [18,8,2] false :=
  horizontalCode (m:=6) (by decide +kernel) bs6_0864 (by decide +kernel)

end
end KiwiLean.S0047.BaseCert
