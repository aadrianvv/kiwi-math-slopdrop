import KiwiLean.S0047.BaseGeo9Part013
import KiwiLean.S0047.BaseSigned7_021
import KiwiLean.S0047.BaseSigned7_027
import KiwiLean.S0047.BaseSigned7_032
import KiwiLean.S0047.BaseSigned7_037
import KiwiLean.S0047.BaseSigned7_043
import KiwiLean.S0047.BaseSigned7_047
import KiwiLean.S0047.BaseSigned7_048
import KiwiLean.S0047.BaseSigned7_050
import KiwiLean.S0047.BaseSigned7_052
import KiwiLean.S0047.BaseSigned7_053
import KiwiLean.S0047.BaseSigned7_054
import KiwiLean.S0047.CyclicBaseTree
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem sbb9_1850 : Supported 7 bb9_1850 := ⟨(fun | true=>bs7_1360 | false=>bs7_1361),(fun | true=>bs7_1706 | false=>bs7_1707)⟩
theorem sbb9_1854 : Supported 7 bb9_1854 := ⟨(fun | true=>bs7_0760 | false=>bs7_0761),(fun | true=>bs7_1180 | false=>bs7_1181)⟩
theorem sbb9_1857 : Supported 7 bb9_1857 := ⟨(fun | true=>bs7_1566 | false=>bs7_1567),(fun | true=>bs7_1822 | false=>bs7_1823)⟩
theorem sbb9_1862 : Supported 7 bb9_1862 := ⟨(fun | true=>bs7_0986 | false=>bs7_0987),(fun | true=>bs7_1360 | false=>bs7_1361)⟩
theorem sbb9_1865 : Supported 7 bb9_1865 := ⟨(fun | true=>bs7_1706 | false=>bs7_1707),(fun | true=>bs7_1906 | false=>bs7_1907)⟩
theorem sbb9_1869 : Supported 7 bb9_1869 := ⟨(fun | true=>bs7_1180 | false=>bs7_1181),(fun | true=>bs7_1566 | false=>bs7_1567)⟩
theorem sbb9_1872 : Supported 7 bb9_1872 := ⟨(fun | true=>bs7_1822 | false=>bs7_1823),(fun | true=>bs7_1958 | false=>bs7_1959)⟩
theorem sbb9_1877 : Supported 7 bb9_1877 := ⟨⟨(fun | true=>bs7_1360 | false=>bs7_1361),(fun | true=>bs7_1706 | false=>bs7_1707)⟩,(fun | true=>bs7_1906 | false=>bs7_1907)⟩
theorem sbb9_1882 : Supported 7 bb9_1882 := ⟨(fun | true=>bs7_1706 | false=>bs7_1707),(fun | true=>bs7_1958 | false=>bs7_1959)⟩
theorem sbb9_1886 : Supported 7 bb9_1886 := ⟨⟨(fun | true=>bs7_1822 | false=>bs7_1823),(fun | true=>bs7_1906 | false=>bs7_1907)⟩,(fun | true=>bs7_1958 | false=>bs7_1959)⟩
theorem sbb9_1891 : Supported 7 bb9_1891 := (fun | true=>bs7_1906 | false=>bs7_1907)
theorem sbb9_1894 : Supported 7 bb9_1894 := ⟨(fun | true=>bs7_1706 | false=>bs7_1707),(fun | true=>bs7_0760 | false=>bs7_0761)⟩
theorem sbb9_1898 : Supported 7 bb9_1898 := ⟨⟨(fun | true=>bs7_1706 | false=>bs7_1707),(fun | true=>bs7_1906 | false=>bs7_1907)⟩,(fun | true=>bs7_1958 | false=>bs7_1959)⟩
theorem sbb9_1903 : Supported 7 bb9_1903 := (fun | true=>bs7_1906 | false=>bs7_1907)
theorem sbb9_1905 : Supported 7 bb9_1905 := ⟨⟨(fun | true=>bs7_1566 | false=>bs7_1567),(fun | true=>bs7_1706 | false=>bs7_1707)⟩,(fun | true=>bs7_1906 | false=>bs7_1907)⟩
theorem sbb9_1910 : Supported 7 bb9_1910 := ⟨⟨(fun | true=>bs7_1708 | false=>bs7_1709),(fun | true=>bs7_1824 | false=>bs7_1825)⟩,(fun | true=>bs7_1908 | false=>bs7_1909)⟩
theorem sbb9_1919 : Supported 7 bb9_1919 := ⟨(fun | true=>bs7_1722 | false=>bs7_1723),(fun | true=>bs7_1360 | false=>bs7_1361)⟩
theorem sbb9_1922 : Supported 7 bb9_1922 := ⟨(fun | true=>bs7_1750 | false=>bs7_1751),(fun | true=>bs7_1708 | false=>bs7_1709)⟩
theorem sbb9_1927 : Supported 7 bb9_1927 := ⟨⟨(fun | true=>bs7_1822 | false=>bs7_1823),(fun | true=>bs7_1960 | false=>bs7_1961)⟩,(fun | true=>bs7_1906 | false=>bs7_1907)⟩
theorem sbb9_1932 : Supported 7 bb9_1932 := (fun | true=>bs7_1958 | false=>bs7_1959)
theorem sbb9_1933 : Supported 7 bb9_1933 := (fun | true=>bs7_1906 | false=>bs7_1907)
theorem sbb9_1935 : Supported 7 bb9_1935 := ⟨⟨(fun | true=>bs7_1566 | false=>bs7_1567),(fun | true=>bs7_1706 | false=>bs7_1707)⟩,(fun | true=>bs7_1906 | false=>bs7_1907)⟩
theorem sbb9_1941 : Supported 7 bb9_1941 := ⟨⟨(fun | true=>bs7_1708 | false=>bs7_1709),(fun | true=>bs7_1824 | false=>bs7_1825)⟩,(fun | true=>bs7_1908 | false=>bs7_1909)⟩
theorem sbb9_1946 : Supported 7 bb9_1946 := (fun | true=>bs7_1722 | false=>bs7_1723)
theorem sbb9_1949 : Supported 7 bb9_1949 := ⟨⟨(fun | true=>bs7_1706 | false=>bs7_1707),(fun | true=>bs7_1822 | false=>bs7_1823)⟩,(fun | true=>bs7_1722 | false=>bs7_1723)⟩
theorem sbb9_1954 : Supported 7 bb9_1954 := (fun | true=>bs7_1906 | false=>bs7_1907)
theorem sbb9_1955 : Supported 7 bb9_1955 := (fun | true=>bs7_1722 | false=>bs7_1723)
theorem sbb9_1959 : Supported 7 bb9_1959 := ⟨(fun | true=>bs7_1734 | false=>bs7_1735),⟨(fun | true=>bs7_1708 | false=>bs7_1709),(fun | true=>bs7_0986 | false=>bs7_0987)⟩⟩
theorem sbb9_1966 : Supported 7 bb9_1966 := (fun | true=>bs7_1834 | false=>bs7_1835)
theorem sbb9_1968 : Supported 7 bb9_1968 := ⟨⟨(fun | true=>bs7_1180 | false=>bs7_1181),(fun | true=>bs7_1706 | false=>bs7_1707)⟩,(fun | true=>bs7_1360 | false=>bs7_1361)⟩
theorem sbb9_1973 : Supported 7 bb9_1973 := (fun | true=>bs7_1566 | false=>bs7_1567)
theorem sbb9_1975 : Supported 7 bb9_1975 := ⟨⟨(fun | true=>bs7_1566 | false=>bs7_1567),(fun | true=>bs7_1822 | false=>bs7_1823)⟩,(fun | true=>bs7_1822 | false=>bs7_1823)⟩
theorem sbb9_1980 : Supported 7 bb9_1980 := (fun | true=>bs7_1824 | false=>bs7_1825)
theorem sbb9_1984 : Supported 7 bb9_1984 := ⟨⟨(fun | true=>bs7_1706 | false=>bs7_1707),(fun | true=>bs7_1722 | false=>bs7_1723)⟩,(fun | true=>bs7_1734 | false=>bs7_1735)⟩
theorem sbb9_1989 : Supported 7 bb9_1989 := ⟨⟨(fun | true=>bs7_1822 | false=>bs7_1823),(fun | true=>bs7_1824 | false=>bs7_1825)⟩,(fun | true=>bs7_1834 | false=>bs7_1835)⟩
theorem sbb9_1994 : Supported 7 bb9_1994 := (fun | true=>bs7_1722 | false=>bs7_1723)

end
end KiwiLean.S0047.BaseCert
