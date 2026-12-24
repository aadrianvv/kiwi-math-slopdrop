import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_1850 : Cover := (.fork 2 6 (.four [11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [13,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1850 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 0 16) 0 14) 0 13) bb9_1850=true := by decide +kernel
def bb9_1854 : Cover := (.fork 2 2 (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1854 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 0 16) 0 14) 2 4) bb9_1854=true := by decide +kernel
def bb9_1857 : Cover := (.fork 2 6 (.four [12,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [14,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1857 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 0 14) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 0 16) 0 14) bb9_1857=true := by decide +kernel
def bb9_1862 : Cover := (.fork 2 2 (.four [9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1862 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 0 16) 0 15) 2 4) bb9_1862=true := by decide +kernel
def bb9_1865 : Cover := (.fork 2 6 (.four [13,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [15,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1865 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 0 15) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 0 16) 0 15) bb9_1865=true := by decide +kernel
def bb9_1869 : Cover := (.fork 2 2 (.four [10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [12,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1869 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 0 15) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 0 16) 2 4) bb9_1869=true := by decide +kernel
def bb9_1872 : Cover := (.fork 2 6 (.four [14,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [16,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1872 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 0 15) 0 16) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 0 16) bb9_1872=true := by decide +kernel
def bb9_1877 : Cover := (.fork 0 20 (.fork 0 18 (.four [11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [13,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [15,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1877 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 0 17) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 2 3) 3 1) bb9_1877=true := by decide +kernel
def bb9_1882 : Cover := (.fork 0 19 (.four [13,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [16,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1882 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 0 17) 3 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 2 3) bb9_1882=true := by decide +kernel
def bb9_1886 : Cover := (.fork 0 18 (.fork 0 17 (.four [14,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [15,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [16,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1886 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 0 17) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 3 1) bb9_1886=true := by decide +kernel
def bb9_1891 : Cover := (.four [15,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1891 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 0 17) 2 4) 3 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) bb9_1891=true := by decide +kernel
def bb9_1894 : Cover := (.fork 20 0 (.four [13,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1894 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 2 4) 0 17) bb9_1894=true := by decide +kernel
def bb9_1898 : Cover := (.fork 0 20 (.fork 3 1 (.four [13,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [15,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [16,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1898 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 9) 0 18) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 2 4) 2 2) bb9_1898=true := by decide +kernel
def bb9_1903 : Cover := (.four [15,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1903 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 9) 0 18) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 2 4) bb9_1903=true := by decide +kernel
def bb9_1905 : Cover := (.fork 0 15 (.fork 2 5 (.four [12,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [13,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [15,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1905 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 9) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 2 6) bb9_1905=true := by decide +kernel
def bb9_1910 : Cover := (.fork 0 14 (.fork 0 13 (.four [13,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [14,2,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [15,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1910 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 9) 2 5) 2 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) bb9_1910=true := by decide +kernel
def bb9_1919 : Cover := (.fork 18 0 (.four [13,3,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1919 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 3) 1 8) 0 15) 2 5) bb9_1919=true := by decide +kernel
def bb9_1922 : Cover := (.fork 16 0 (.four [13,5,1,1,1,1,1,1,1,1,1,1]) (.four [13,2,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1922 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 3) 1 8) 0 15) bb9_1922=true := by decide +kernel
def bb9_1927 : Cover := (.fork 0 16 (.fork 2 5 (.four [14,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [16,2,1,1,1,1,1,1,1,1,1,1])) (.four [15,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1927 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 3) 1 8) 4 1) 0 17) bb9_1927=true := by decide +kernel
def bb9_1932 : Cover := (.four [16,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1932 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) 0 16) 0 18) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 3) 1 8) 4 1) bb9_1932=true := by decide +kernel
def bb9_1933 : Cover := (.four [15,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1933 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) 0 16) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 3) 1 8) bb9_1933=true := by decide +kernel
def bb9_1935 : Cover := (.fork 0 15 (.fork 2 3 (.four [12,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [13,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [15,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1935 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 3) 2 4) bb9_1935=true := by decide +kernel
def bb9_1941 : Cover := (.fork 0 14 (.fork 0 13 (.four [13,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [14,2,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [15,2,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1941 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) 1 9) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 3) 4 1) bb9_1941=true := by decide +kernel
def bb9_1946 : Cover := (.four [13,3,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1946 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) 1 9) 2 5) 4 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 3) bb9_1946=true := by decide +kernel
def bb9_1949 : Cover := (.fork 4 2 (.fork 0 13 (.four [13,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [14,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [13,3,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1949 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 2 5) 0 14) bb9_1949=true := by decide +kernel
def bb9_1954 : Cover := (.four [15,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1954 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) 3 4) 0 15) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 2 5) bb9_1954=true := by decide +kernel
def bb9_1955 : Cover := (.four [13,3,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1955 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) 3 4) 2 6) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) bb9_1955=true := by decide +kernel
def bb9_1959 : Cover := (.fork 17 0 (.four [13,4,1,1,1,1,1,1,1,1,1,1,1]) (.fork 19 0 (.four [13,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])))
theorem cbb9_1959 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 3 2) 0 13) bb9_1959=true := by decide +kernel
def bb9_1966 : Cover := (.four [14,3,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1966 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 3 2) 1 11) 17 0) bb9_1966=true := by decide +kernel
def bb9_1968 : Cover := (.fork 1 10 (.fork 2 3 (.four [10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [13,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1968 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 14) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 3 2) 1 11) 3 1) bb9_1968=true := by decide +kernel
def bb9_1973 : Cover := (.four [12,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1973 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 14) 17 1) 3 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 3 2) 1 11) bb9_1973=true := by decide +kernel
def bb9_1975 : Cover := (.fork 2 2 (.fork 3 1 (.four [12,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [14,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [14,1,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1975 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 14) 1 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 3 2) 2 3) bb9_1975=true := by decide +kernel
def bb9_1980 : Cover := (.four [14,2,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1980 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 14) 1 12) 2 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 3 2) bb9_1980=true := by decide +kernel
def bb9_1984 : Cover := (.fork 2 5 (.fork 1 11 (.four [13,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [13,3,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [13,4,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1984 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 4 1) 3 3) 0 13) bb9_1984=true := by decide +kernel
def bb9_1989 : Cover := (.fork 2 4 (.fork 2 3 (.four [14,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [14,2,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [14,3,1,1,1,1,1,1,1,1,1,1,1]))
theorem cbb9_1989 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 3 3) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 4 1) 3 3) bb9_1989=true := by decide +kernel
def bb9_1994 : Cover := (.four [13,3,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb9_1994 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 3 3) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 4 1) bb9_1994=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
