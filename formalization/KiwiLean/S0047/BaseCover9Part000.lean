import KiwiLean.S0047.BaseGeo9Part000
import KiwiLean.S0047.BaseSigned7_037
import KiwiLean.S0047.BaseSigned7_039
import KiwiLean.S0047.BaseSigned7_041
import KiwiLean.S0047.BaseSigned7_043
import KiwiLean.S0047.BaseSigned7_046
import KiwiLean.S0047.BaseSigned7_049
import KiwiLean.S0047.BaseSigned7_052
import KiwiLean.S0047.BaseSigned7_054
import KiwiLean.S0047.BaseSigned7_055
import KiwiLean.S0047.BaseSigned7_056
import KiwiLean.S0047.BaseSigned7_057
import KiwiLean.S0047.BaseSigned7_058
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb9_0011 : Supported 7 bb9_0011 := (fun | true=>bs7_2106 | false=>bs7_2107)
theorem sbb9_0013 : Supported 7 bb9_0013 := (fun | true=>bs7_2104 | false=>bs7_2105)
theorem sbb9_0014 : Supported 7 bb9_0014 := ⟨(fun | true=>bs7_2106 | false=>bs7_2107),⟨(fun | true=>bs7_2106 | false=>bs7_2107),(fun | true=>bs7_2114 | false=>bs7_2115)⟩⟩
theorem sbb9_0020 : Supported 7 bb9_0020 := (fun | true=>bs7_2094 | false=>bs7_2095)
theorem sbb9_0022 : Supported 7 bb9_0022 := ⟨(fun | true=>bs7_2106 | false=>bs7_2107),(fun | true=>bs7_2110 | false=>bs7_2111)⟩
theorem sbb9_0025 : Supported 7 bb9_0025 := ⟨(fun | true=>bs7_2106 | false=>bs7_2107),(fun | true=>bs7_2110 | false=>bs7_2111)⟩
theorem sbb9_0028 : Supported 7 bb9_0028 := ⟨(fun | true=>bs7_2118 | false=>bs7_2119),(fun | true=>bs7_2106 | false=>bs7_2107)⟩
theorem sbb9_0031 : Supported 7 bb9_0031 := ⟨(fun | true=>bs7_2118 | false=>bs7_2119),(fun | true=>bs7_2106 | false=>bs7_2107)⟩
theorem sbb9_0034 : Supported 7 bb9_0034 := ⟨(fun | true=>bs7_2086 | false=>bs7_2087),(fun | true=>bs7_2008 | false=>bs7_2009)⟩
theorem sbb9_0038 : Supported 7 bb9_0038 := ⟨(fun | true=>bs7_2052 | false=>bs7_2053),(fun | true=>bs7_1992 | false=>bs7_1993)⟩
theorem sbb9_0042 : Supported 7 bb9_0042 := ⟨(fun | true=>bs7_2018 | false=>bs7_2019),(fun | true=>bs7_1892 | false=>bs7_1893)⟩
theorem sbb9_0045 : Supported 7 bb9_0045 := ⟨(fun | true=>bs7_1994 | false=>bs7_1995),(fun | true=>bs7_1892 | false=>bs7_1893)⟩
theorem sbb9_0052 : Supported 7 bb9_0052 := (fun | true=>bs7_2032 | false=>bs7_2033)
theorem sbb9_0055 : Supported 7 bb9_0055 := ⟨(fun | true=>bs7_2116 | false=>bs7_2117),(fun | true=>bs7_2112 | false=>bs7_2113)⟩
theorem sbb9_0058 : Supported 7 bb9_0058 := ⟨(fun | true=>bs7_2094 | false=>bs7_2095),(fun | true=>bs7_2104 | false=>bs7_2105)⟩
theorem sbb9_0061 : Supported 7 bb9_0061 := (fun | true=>bs7_2094 | false=>bs7_2095)
theorem sbb9_0062 : Supported 7 bb9_0062 := (fun | true=>bs7_1952 | false=>bs7_1953)
theorem sbb9_0063 : Supported 7 bb9_0063 := (fun | true=>bs7_1686 | false=>bs7_1687)
theorem sbb9_0067 : Supported 7 bb9_0067 := ⟨(fun | true=>bs7_1888 | false=>bs7_1889),(fun | true=>bs7_1798 | false=>bs7_1799)⟩
theorem sbb9_0072 : Supported 7 bb9_0072 := ⟨(fun | true=>bs7_2048 | false=>bs7_2049),(fun | true=>bs7_2050 | false=>bs7_2051)⟩
theorem sbb9_0075 : Supported 7 bb9_0075 := ⟨(fun | true=>bs7_2044 | false=>bs7_2045),(fun | true=>bs7_2046 | false=>bs7_2047)⟩
theorem sbb9_0079 : Supported 7 bb9_0079 := ⟨(fun | true=>bs7_2038 | false=>bs7_2039),(fun | true=>bs7_2042 | false=>bs7_2043)⟩
theorem sbb9_0082 : Supported 7 bb9_0082 := ⟨(fun | true=>bs7_2032 | false=>bs7_2033),(fun | true=>bs7_2036 | false=>bs7_2037)⟩
theorem sbb9_0088 : Supported 7 bb9_0088 := ⟨(fun | true=>bs7_2100 | false=>bs7_2101),(fun | true=>bs7_2102 | false=>bs7_2103)⟩
theorem sbb9_0091 : Supported 7 bb9_0091 := ⟨(fun | true=>bs7_2096 | false=>bs7_2097),(fun | true=>bs7_2098 | false=>bs7_2099)⟩
theorem sbb9_0094 : Supported 7 bb9_0094 := ⟨(fun | true=>bs7_2092 | false=>bs7_2093),(fun | true=>bs7_2066 | false=>bs7_2067)⟩
theorem sbb9_0100 : Supported 7 bb9_0100 := ⟨(fun | true=>bs7_2092 | false=>bs7_2093),(fun | true=>bs7_2066 | false=>bs7_2067)⟩
theorem sbb9_0103 : Supported 7 bb9_0103 := ⟨(fun | true=>bs7_2092 | false=>bs7_2093),(fun | true=>bs7_2066 | false=>bs7_2067)⟩
theorem sbb9_0106 : Supported 7 bb9_0106 := (fun | true=>bs7_2066 | false=>bs7_2067)
theorem sbb9_0109 : Supported 7 bb9_0109 := ⟨(fun | true=>bs7_2092 | false=>bs7_2093),(fun | true=>bs7_2066 | false=>bs7_2067)⟩
theorem sbb9_0112 : Supported 7 bb9_0112 := ⟨(fun | true=>bs7_2066 | false=>bs7_2067),(fun | true=>bs7_2092 | false=>bs7_2093)⟩
theorem sbb9_0115 : Supported 7 bb9_0115 := (fun | true=>bs7_2084 | false=>bs7_2085)
theorem sbb9_0116 : Supported 7 bb9_0116 := (fun | true=>bs7_1434 | false=>bs7_1435)
theorem sbb9_0121 : Supported 7 bb9_0121 := ⟨(fun | true=>bs7_1950 | false=>bs7_1951),(fun | true=>bs7_2108 | false=>bs7_2109)⟩
theorem sbb9_0124 : Supported 7 bb9_0124 := ⟨(fun | true=>bs7_1564 | false=>bs7_1565),(fun | true=>bs7_2102 | false=>bs7_2103)⟩
theorem sbb9_0127 : Supported 7 bb9_0127 := ⟨⟨(fun | true=>bs7_1500 | false=>bs7_1501),(fun | true=>bs7_2088 | false=>bs7_2089)⟩,(fun | true=>bs7_1354 | false=>bs7_1355)⟩

end
end KiwiLean.S0047.BaseCert
