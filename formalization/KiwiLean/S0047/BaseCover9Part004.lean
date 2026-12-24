import KiwiLean.S0047.BaseGeo9Part004
import KiwiLean.S0047.BaseSigned7_000
import KiwiLean.S0047.BaseSigned7_005
import KiwiLean.S0047.BaseSigned7_010
import KiwiLean.S0047.BaseSigned7_034
import KiwiLean.S0047.BaseSigned7_039
import KiwiLean.S0047.BaseSigned7_044
import KiwiLean.S0047.BaseSigned7_047
import KiwiLean.S0047.BaseSigned7_048
import KiwiLean.S0047.BaseSigned7_050
import KiwiLean.S0047.BaseSigned7_051
import KiwiLean.S0047.BaseSigned7_053
import KiwiLean.S0047.BaseSigned7_054
import KiwiLean.S0047.BaseSigned7_055
import KiwiLean.S0047.BaseSigned7_056
import KiwiLean.S0047.BaseSigned7_057
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb9_0574 : Supported 7 bb9_0574 := ⟨(fun | true=>bs7_1908 | false=>bs7_1909),(fun | true=>bs7_1928 | false=>bs7_1929)⟩
theorem sbb9_0577 : Supported 7 bb9_0577 := ⟨(fun | true=>bs7_1908 | false=>bs7_1909),(fun | true=>bs7_1944 | false=>bs7_1945)⟩
theorem sbb9_0580 : Supported 7 bb9_0580 := ⟨⟨(fun | true=>bs7_1734 | false=>bs7_1735),(fun | true=>bs7_1928 | false=>bs7_1929)⟩,(fun | true=>bs7_1944 | false=>bs7_1945)⟩
theorem sbb9_0585 : Supported 7 bb9_0585 := ⟨(fun | true=>bs7_1938 | false=>bs7_1939),(fun | true=>bs7_1254 | false=>bs7_1255)⟩
theorem sbb9_0588 : Supported 7 bb9_0588 := ⟨(fun | true=>bs7_1930 | false=>bs7_1931),(fun | true=>bs7_1592 | false=>bs7_1593)⟩
theorem sbb9_0594 : Supported 7 bb9_0594 := ⟨(fun | true=>bs7_1856 | false=>bs7_1857),⟨(fun | true=>bs7_1856 | false=>bs7_1857),(fun | true=>bs7_1930 | false=>bs7_1931)⟩⟩
theorem sbb9_0599 : Supported 7 bb9_0599 := (fun | true=>bs7_1930 | false=>bs7_1931)
theorem sbb9_0602 : Supported 7 bb9_0602 := ⟨⟨(fun | true=>bs7_1592 | false=>bs7_1593),(fun | true=>bs7_1414 | false=>bs7_1415)⟩,(fun | true=>bs7_1414 | false=>bs7_1415)⟩
theorem sbb9_0607 : Supported 7 bb9_0607 := ⟨(fun | true=>bs7_1592 | false=>bs7_1593),(fun | true=>bs7_1724 | false=>bs7_1725)⟩
theorem sbb9_0610 : Supported 7 bb9_0610 := (fun | true=>bs7_1592 | false=>bs7_1593)
theorem sbb9_0614 : Supported 7 bb9_0614 := (fun | true=>bs7_2074 | false=>bs7_2075)
theorem sbb9_0617 : Supported 7 bb9_0617 := (fun | true=>bs7_1972 | false=>bs7_1973)
theorem sbb9_0618 : Supported 7 bb9_0618 := ⟨⟨(fun | true=>bs7_1972 | false=>bs7_1973),(fun | true=>bs7_2002 | false=>bs7_2003)⟩,(fun | true=>bs7_2002 | false=>bs7_2003)⟩
theorem sbb9_0624 : Supported 7 bb9_0624 := ⟨(fun | true=>bs7_2060 | false=>bs7_2061),(fun | true=>bs7_2076 | false=>bs7_2077)⟩
theorem sbb9_0628 : Supported 7 bb9_0628 := ⟨⟨(fun | true=>bs7_2026 | false=>bs7_2027),(fun | true=>bs7_2056 | false=>bs7_2057)⟩,(fun | true=>bs7_2024 | false=>bs7_2025)⟩
theorem sbb9_0633 : Supported 7 bb9_0633 := (fun | true=>bs7_2024 | false=>bs7_2025)
theorem sbb9_0638 : Supported 7 bb9_0638 := (fun | true=>bs7_2054 | false=>bs7_2055)
theorem sbb9_0640 : Supported 7 bb9_0640 := ⟨(fun | true=>bs7_2000 | false=>bs7_2001),(fun | true=>bs7_2022 | false=>bs7_2023)⟩
theorem sbb9_0643 : Supported 7 bb9_0643 := ⟨(fun | true=>bs7_1924 | false=>bs7_1925),(fun | true=>bs7_1998 | false=>bs7_1999)⟩
theorem sbb9_0646 : Supported 7 bb9_0646 := ⟨(fun | true=>bs7_1916 | false=>bs7_1917),⟨(fun | true=>bs7_1962 | false=>bs7_1963),(fun | true=>bs7_2020 | false=>bs7_2021)⟩⟩
theorem sbb9_0652 : Supported 7 bb9_0652 := ⟨(fun | true=>bs7_1836 | false=>bs7_1837),⟨(fun | true=>bs7_1910 | false=>bs7_1911),(fun | true=>bs7_1996 | false=>bs7_1997)⟩⟩
theorem sbb9_0657 : Supported 7 bb9_0657 := ⟨⟨(fun | true=>bs7_1826 | false=>bs7_1827),(fun | true=>bs7_1958 | false=>bs7_1959)⟩,(fun | true=>bs7_1826 | false=>bs7_1827)⟩
theorem sbb9_0662 : Supported 7 bb9_0662 := ⟨(fun | true=>bs7_1958 | false=>bs7_1959),(fun | true=>bs7_1724 | false=>bs7_1725)⟩
theorem sbb9_0666 : Supported 7 bb9_0666 := ⟨(fun | true=>bs7_1982 | false=>bs7_1983),(fun | true=>bs7_1724 | false=>bs7_1725)⟩
theorem sbb9_0673 : Supported 7 bb9_0673 := ⟨(fun | true=>bs7_1958 | false=>bs7_1959),(fun | true=>bs7_2054 | false=>bs7_2055)⟩
theorem sbb9_0676 : Supported 7 bb9_0676 := ⟨(fun | true=>bs7_1958 | false=>bs7_1959),(fun | true=>bs7_2054 | false=>bs7_2055)⟩
theorem sbb9_0679 : Supported 7 bb9_0679 := ⟨⟨(fun | true=>bs7_1910 | false=>bs7_1911),(fun | true=>bs7_1962 | false=>bs7_1963)⟩,(fun | true=>bs7_1998 | false=>bs7_1999)⟩
theorem sbb9_0686 : Supported 7 bb9_0686 := ⟨⟨(fun | true=>bs7_1826 | false=>bs7_1827),(fun | true=>bs7_1910 | false=>bs7_1911)⟩,(fun | true=>bs7_1962 | false=>bs7_1963)⟩
theorem sbb9_0691 : Supported 7 bb9_0691 := ⟨(fun | true=>bs7_1996 | false=>bs7_1997),(fun | true=>bs7_1998 | false=>bs7_1999)⟩
theorem sbb9_0694 : Supported 7 bb9_0694 := (fun | true=>bs7_1962 | false=>bs7_1963)
theorem sbb9_0697 : Supported 7 bb9_0697 := ⟨⟨(fun | true=>bs7_1996 | false=>bs7_1997),(fun | true=>bs7_2054 | false=>bs7_2055)⟩,(fun | true=>bs7_1970 | false=>bs7_1971)⟩
theorem sbb9_0702 : Supported 7 bb9_0702 := (fun | true=>bs7_1916 | false=>bs7_1917)
theorem sbb9_0703 : Supported 7 bb9_0703 := (fun | true=>bs7_1916 | false=>bs7_1917)
theorem sbb9_0709 : Supported 7 bb9_0709 := True.intro
theorem sbb9_0712 : Supported 7 bb9_0712 := ⟨(fun | true=>bs7_0208 | false=>bs7_0209),(fun | true=>bs7_0028 | false=>bs7_0029)⟩
theorem sbb9_0715 : Supported 7 bb9_0715 := ⟨(fun | true=>bs7_0372 | false=>bs7_0373),(fun | true=>bs7_0028 | false=>bs7_0029)⟩

end
end KiwiLean.S0047.BaseCert
