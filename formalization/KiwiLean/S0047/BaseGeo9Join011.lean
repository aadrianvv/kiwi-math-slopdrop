import KiwiLean.S0047.BaseGeo9Join010
import KiwiLean.S0047.BaseGeo9Part013
import KiwiLean.S0047.BaseGeo9Part014
import KiwiLean.S0047.BaseGeo9Part015
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_1983 : Cover := .fork 0 13 bb9_1984 bb9_1989
theorem cbb9_1983 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 4 1) 3 3) bb9_1983=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1984,cbb9_1989⟩
def bb9_1982 : Cover := .fork 3 3 bb9_1983 bb9_1994
theorem cbb9_1982 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 4 1) bb9_1982=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1983,cbb9_1994⟩
def bb9_1996 : Cover := .fork 4 2 bb9_1997 bb9_2002
theorem cbb9_1996 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 3 3) 4 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 2 4) bb9_1996=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1997,cbb9_2002⟩
def bb9_1995 : Cover := .fork 2 4 bb9_1996 bb9_2003
theorem cbb9_1995 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 3 3) 4 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) bb9_1995=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1996,cbb9_2003⟩
def bb9_1981 : Cover := .fork 4 1 bb9_1982 bb9_1995
theorem cbb9_1981 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 3 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) bb9_1981=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1982,cbb9_1995⟩
def bb9_1957 : Cover := .fork 3 2 bb9_1958 bb9_1981
theorem cbb9_1957 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) bb9_1957=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1958,cbb9_1981⟩
def bb9_2007 : Cover := .fork 1 10 bb9_2008 bb9_2013
theorem cbb9_2007 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 2 3) 1 11) 2 2) bb9_2007=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2008,cbb9_2013⟩
def bb9_2019 : Cover := .fork 0 15 bb9_2020 bb9_2023
theorem cbb9_2019 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 15) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 2 3) 1 11) 0 16) bb9_2019=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2020,cbb9_2023⟩
def bb9_2018 : Cover := .fork 0 16 bb9_2019 bb9_2026
theorem cbb9_2018 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 15) 2 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 2 3) 1 11) bb9_2018=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2019,cbb9_2026⟩
def bb9_2006 : Cover := .fork 2 2 bb9_2007 bb9_2018
theorem cbb9_2006 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 15) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 2 3) 1 11) bb9_2006=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2007,cbb9_2018⟩
def bb9_2005 : Cover := .fork 1 11 bb9_2006 bb9_2027
theorem cbb9_2005 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 15) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 2 3) bb9_2005=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2006,cbb9_2027⟩
def bb9_2033 : Cover := .fork 1 10 bb9_2034 bb9_2039
theorem cbb9_2033 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 15) 2 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 15) bb9_2033=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2034,cbb9_2039⟩
def bb9_2032 : Cover := .fork 0 15 bb9_2033 bb9_2040
theorem cbb9_2032 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 15) 2 4) (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) bb9_2032=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2033,cbb9_2040⟩
def bb9_2004 : Cover := .fork 2 3 bb9_2005 bb9_2032
theorem cbb9_2004 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 15) (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) bb9_2004=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2005,cbb9_2032⟩
def bb9_1956 : Cover := .fork 0 14 bb9_1957 bb9_2004
theorem cbb9_1956 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) bb9_1956=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1957,cbb9_2004⟩
def bb9_1840 : Cover := .fork 1 9 bb9_1841 bb9_1956
theorem cbb9_1840 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) bb9_1840=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1841,cbb9_1956⟩
def bb9_1644 : Cover := .fork 0 12 bb9_1645 bb9_1840
theorem cbb9_1644 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) bb9_1644=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1645,cbb9_1840⟩
def bb9_2047 : Cover := .fork 1 9 bb9_2048 bb9_2049
theorem cbb9_2047 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 0 13) 0 11) 21 0) bb9_2047=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2048,cbb9_2049⟩
def bb9_2046 : Cover := .fork 21 0 bb9_2047 bb9_2054
theorem cbb9_2046 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 0 13) 0 11) bb9_2046=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2047,cbb9_2054⟩
def bb9_2064 : Cover := .fork 2 3 bb9_2065 bb9_2068
theorem cbb9_2064 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 0 12) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 0 13) 1 10) bb9_2064=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2065,cbb9_2068⟩
def bb9_2063 : Cover := .fork 1 10 bb9_2064 bb9_2071
theorem cbb9_2063 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 0 12) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 0 13) bb9_2063=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2064,cbb9_2071⟩
def bb9_2059 : Cover := .fork 0 12 bb9_2060 bb9_2063
theorem cbb9_2059 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 0 13) bb9_2059=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2060,cbb9_2063⟩
def bb9_2045 : Cover := .fork 0 11 bb9_2046 bb9_2059
theorem cbb9_2045 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 0 13) bb9_2045=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2046,cbb9_2059⟩
def bb9_2081 : Cover := .fork 2 2 bb9_2082 bb9_2087
theorem cbb9_2081 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 0 14) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 3 2) bb9_2081=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2082,cbb9_2087⟩
def bb9_2075 : Cover := .fork 1 9 bb9_2076 bb9_2081
theorem cbb9_2075 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 3 2) bb9_2075=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2076,cbb9_2081⟩
def bb9_2089 : Cover := .fork 0 15 bb9_2090 bb9_2095
theorem cbb9_2089 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 0 14) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) 4 2) bb9_2089=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2090,cbb9_2095⟩
def bb9_2088 : Cover := .fork 4 2 bb9_2089 bb9_2096
theorem cbb9_2088 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 0 14) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) bb9_2088=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2089,cbb9_2096⟩
def bb9_2074 : Cover := .fork 3 2 bb9_2075 bb9_2088
theorem cbb9_2074 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 0 14) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) bb9_2074=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2075,cbb9_2088⟩
def bb9_2044 : Cover := .fork 0 13 bb9_2045 bb9_2074
theorem cbb9_2044 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 6 1) bb9_2044=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2045,cbb9_2074⟩
def bb9_2100 : Cover := .fork 2 3 bb9_2101 bb9_2102
theorem cbb9_2100 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 0 12) 4 2) 20 0) bb9_2100=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2101,cbb9_2102⟩
def bb9_2099 : Cover := .fork 20 0 bb9_2100 bb9_2107
theorem cbb9_2099 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 0 12) 4 2) bb9_2099=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2100,cbb9_2107⟩
def bb9_2112 : Cover := .fork 2 3 bb9_2113 bb9_2116
theorem cbb9_2112 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 0 12) bb9_2112=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2113,cbb9_2116⟩
def bb9_2098 : Cover := .fork 4 2 bb9_2099 bb9_2112
theorem cbb9_2098 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 0 12) bb9_2098=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2099,cbb9_2112⟩
def bb9_2126 : Cover := .fork 0 14 bb9_2127 bb9_2132
theorem cbb9_2126 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) 0 13) 1 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 3 2) bb9_2126=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2127,cbb9_2132⟩
def bb9_2120 : Cover := .fork 1 9 bb9_2121 bb9_2126
theorem cbb9_2120 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 3 2) bb9_2120=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2121,cbb9_2126⟩
def bb9_2134 : Cover := .fork 0 14 bb9_2135 bb9_2140
theorem cbb9_2134 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) 0 13) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) 4 2) bb9_2134=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2135,cbb9_2140⟩
def bb9_2133 : Cover := .fork 4 2 bb9_2134 bb9_2141
theorem cbb9_2133 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) 0 13) 3 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) bb9_2133=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2134,cbb9_2141⟩
def bb9_2119 : Cover := .fork 3 2 bb9_2120 bb9_2133
theorem cbb9_2119 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) 0 13) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) bb9_2119=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2120,cbb9_2133⟩
def bb9_2097 : Cover := .fork 0 12 bb9_2098 bb9_2119
theorem cbb9_2097 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 6 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) bb9_2097=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2098,cbb9_2119⟩
def bb9_2043 : Cover := .fork 6 1 bb9_2044 bb9_2097
theorem cbb9_2043 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 2 4) bb9_2043=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2044,cbb9_2097⟩
def bb9_2145 : Cover := .fork 18 0 bb9_2146 bb9_2147
theorem cbb9_2145 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 0 11) 4 2) bb9_2145=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2146,cbb9_2147⟩
def bb9_2154 : Cover := .fork 5 2 bb9_2155 bb9_2158
theorem cbb9_2154 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 0 11) 2 6) 2 5) bb9_2154=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2155,cbb9_2158⟩
def bb9_2161 : Cover := .fork 5 2 bb9_2162 bb9_2165
theorem cbb9_2161 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 4 3) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 0 11) 2 6) bb9_2161=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2162,cbb9_2165⟩
def bb9_2153 : Cover := .fork 2 5 bb9_2154 bb9_2161
theorem cbb9_2153 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 0 11) 2 6) bb9_2153=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2154,cbb9_2161⟩
def bb9_2169 : Cover := .fork 5 2 bb9_2170 bb9_2173
theorem cbb9_2169 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 4 3) 2 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 0 11) 2 7) bb9_2169=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2170,cbb9_2173⟩

end
end KiwiLean.S0047.BaseCert
