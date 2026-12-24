import KiwiLean.S0047.BaseGeo9Part028
import KiwiLean.S0047.BaseSigned7_000
import KiwiLean.S0047.BaseSigned7_001
import KiwiLean.S0047.BaseSigned7_003
import KiwiLean.S0047.BaseSigned7_005
import KiwiLean.S0047.BaseSigned7_006
import KiwiLean.S0047.BaseSigned7_010
import KiwiLean.S0047.BaseSigned7_011
import KiwiLean.S0047.BaseSigned7_015
import KiwiLean.S0047.BaseSigned7_021
import KiwiLean.S0047.BaseSigned7_022
import KiwiLean.S0047.BaseSigned7_027
import KiwiLean.S0047.BaseSigned7_028
import KiwiLean.S0047.BaseSigned7_029
import KiwiLean.S0047.BaseSigned7_033
import KiwiLean.S0047.BaseSigned7_034
import KiwiLean.S0047.BaseSigned7_035
import KiwiLean.S0047.BaseSigned7_036
import KiwiLean.S0047.BaseSigned7_037
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb9_3933 : Supported 7 bb9_3933 := ⟨(fun | true=>bs7_1320 | false=>bs7_1321),(fun | true=>bs7_1244 | false=>bs7_1245)⟩
theorem sbb9_3937 : Supported 7 bb9_3937 := ⟨(fun | true=>bs7_1302 | false=>bs7_1303),⟨(fun | true=>bs7_1244 | false=>bs7_1245),(fun | true=>bs7_1300 | false=>bs7_1301)⟩⟩
theorem sbb9_3942 : Supported 7 bb9_3942 := (fun | true=>bs7_1300 | false=>bs7_1301)
theorem sbb9_3944 : Supported 7 bb9_3944 := ⟨⟨(fun | true=>bs7_1344 | false=>bs7_1345),(fun | true=>bs7_1324 | false=>bs7_1325)⟩,(fun | true=>bs7_1280 | false=>bs7_1281)⟩
theorem sbb9_3950 : Supported 7 bb9_3950 := (fun | true=>bs7_1280 | false=>bs7_1281)
theorem sbb9_3951 : Supported 7 bb9_3951 := ⟨(fun | true=>bs7_1300 | false=>bs7_1301),⟨(fun | true=>bs7_1320 | false=>bs7_1321),(fun | true=>bs7_1350 | false=>bs7_1351)⟩⟩
theorem sbb9_3960 : Supported 7 bb9_3960 := ⟨(fun | true=>bs7_1198 | false=>bs7_1199),⟨(fun | true=>bs7_0818 | false=>bs7_0819),(fun | true=>bs7_1050 | false=>bs7_1051)⟩⟩
theorem sbb9_3966 : Supported 7 bb9_3966 := ⟨(fun | true=>bs7_1198 | false=>bs7_1199),(fun | true=>bs7_1242 | false=>bs7_1243)⟩
theorem sbb9_3969 : Supported 7 bb9_3969 := ⟨(fun | true=>bs7_1018 | false=>bs7_1019),(fun | true=>bs7_1242 | false=>bs7_1243)⟩
theorem sbb9_3972 : Supported 7 bb9_3972 := ⟨⟨(fun | true=>bs7_1198 | false=>bs7_1199),(fun | true=>bs7_1242 | false=>bs7_1243)⟩,(fun | true=>bs7_1242 | false=>bs7_1243)⟩
theorem sbb9_3979 : Supported 7 bb9_3979 := ⟨(fun | true=>bs7_1198 | false=>bs7_1199),(fun | true=>bs7_1278 | false=>bs7_1279)⟩
theorem sbb9_3982 : Supported 7 bb9_3982 := ⟨(fun | true=>bs7_1198 | false=>bs7_1199),(fun | true=>bs7_1278 | false=>bs7_1279)⟩
theorem sbb9_3986 : Supported 7 bb9_3986 := ⟨⟨(fun | true=>bs7_1210 | false=>bs7_1211),(fun | true=>bs7_1298 | false=>bs7_1299)⟩,(fun | true=>bs7_1242 | false=>bs7_1243)⟩
theorem sbb9_3991 : Supported 7 bb9_3991 := (fun | true=>bs7_1278 | false=>bs7_1279)
theorem sbb9_3994 : Supported 7 bb9_3994 := ⟨(fun | true=>bs7_0778 | false=>bs7_0779),⟨(fun | true=>bs7_1276 | false=>bs7_1277),(fun | true=>bs7_1196 | false=>bs7_1197)⟩⟩
theorem sbb9_4000 : Supported 7 bb9_4000 := ⟨⟨(fun | true=>bs7_0778 | false=>bs7_0779),(fun | true=>bs7_1196 | false=>bs7_1197)⟩,(fun | true=>bs7_1240 | false=>bs7_1241)⟩
theorem sbb9_4005 : Supported 7 bb9_4005 := ⟨⟨(fun | true=>bs7_1004 | false=>bs7_1005),(fun | true=>bs7_1240 | false=>bs7_1241)⟩,(fun | true=>bs7_1208 | false=>bs7_1209)⟩
theorem sbb9_4012 : Supported 7 bb9_4012 := ⟨(fun | true=>bs7_1276 | false=>bs7_1277),(fun | true=>bs7_1004 | false=>bs7_1005)⟩
theorem sbb9_4015 : Supported 7 bb9_4015 := ⟨(fun | true=>bs7_1016 | false=>bs7_1017),(fun | true=>bs7_1240 | false=>bs7_1241)⟩
theorem sbb9_4018 : Supported 7 bb9_4018 := (fun | true=>bs7_1048 | false=>bs7_1049)
theorem sbb9_4024 : Supported 7 bb9_4024 := True.intro
theorem sbb9_4027 : Supported 7 bb9_4027 := ⟨(fun | true=>bs7_0114 | false=>bs7_0115),(fun | true=>bs7_0116 | false=>bs7_0117)⟩
theorem sbb9_4030 : Supported 7 bb9_4030 := ⟨(fun | true=>bs7_0378 | false=>bs7_0379),(fun | true=>bs7_0382 | false=>bs7_0383)⟩
theorem sbb9_4034 : Supported 7 bb9_4034 := ⟨(fun | true=>bs7_0214 | false=>bs7_0215),(fun | true=>bs7_0218 | false=>bs7_0219)⟩
theorem sbb9_4037 : Supported 7 bb9_4037 := ⟨(fun | true=>bs7_0548 | false=>bs7_0549),(fun | true=>bs7_0552 | false=>bs7_0553)⟩
theorem sbb9_4042 : Supported 7 bb9_4042 := True.intro
theorem sbb9_4043 : Supported 7 bb9_4043 := ⟨⟨(fun | true=>bs7_0118 | false=>bs7_0119),(fun | true=>bs7_0386 | false=>bs7_0387)⟩,(fun | true=>bs7_0220 | false=>bs7_0221)⟩
theorem sbb9_4048 : Supported 7 bb9_4048 := ⟨(fun | true=>bs7_0124 | false=>bs7_0125),⟨True.intro,(fun | true=>bs7_0022 | false=>bs7_0023)⟩⟩
theorem sbb9_4056 : Supported 7 bb9_4056 := True.intro
theorem sbb9_4058 : Supported 7 bb9_4058 := ⟨(fun | true=>bs7_0380 | false=>bs7_0381),(fun | true=>bs7_0770 | false=>bs7_0771)⟩
theorem sbb9_4061 : Supported 7 bb9_4061 := ⟨(fun | true=>bs7_0550 | false=>bs7_0551),(fun | true=>bs7_0996 | false=>bs7_0997)⟩
theorem sbb9_4065 : Supported 7 bb9_4065 := ⟨⟨True.intro,(fun | true=>bs7_0772 | false=>bs7_0773)⟩,(fun | true=>bs7_0384 | false=>bs7_0385)⟩
theorem sbb9_4070 : Supported 7 bb9_4070 := ⟨⟨(fun | true=>bs7_0046 | false=>bs7_0047),(fun | true=>bs7_0224 | false=>bs7_0225)⟩,(fun | true=>bs7_0224 | false=>bs7_0225)⟩
theorem sbb9_4077 : Supported 7 bb9_4077 := ⟨True.intro,(fun | true=>bs7_0400 | false=>bs7_0401)⟩
theorem sbb9_4080 : Supported 7 bb9_4080 := ⟨⟨(fun | true=>bs7_0234 | false=>bs7_0235),(fun | true=>bs7_0140 | false=>bs7_0141)⟩,(fun | true=>bs7_0138 | false=>bs7_0139)⟩
theorem sbb9_4085 : Supported 7 bb9_4085 := ⟨⟨True.intro,(fun | true=>bs7_0810 | false=>bs7_0811)⟩,(fun | true=>bs7_0186 | false=>bs7_0187)⟩

end
end KiwiLean.S0047.BaseCert
