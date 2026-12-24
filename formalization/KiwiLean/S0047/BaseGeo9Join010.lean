import KiwiLean.S0047.BaseGeo9Join009
import KiwiLean.S0047.BaseGeo9Part012
import KiwiLean.S0047.BaseGeo9Part013
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_1786 : Cover := .fork 17 0 bb9_1787 bb9_1788
theorem cbb9_1786 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 4 1) bb9_1786=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1787,cbb9_1788⟩
def bb9_1811 : Cover := .fork 3 2 bb9_1812 bb9_1817
theorem cbb9_1811 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 11) 3 3) bb9_1811=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1812,cbb9_1817⟩
def bb9_1809 : Cover := .fork 17 0 bb9_1810 bb9_1811
theorem cbb9_1809 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 11) 3 3) bb9_1809=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1810,cbb9_1811⟩
def bb9_1819 : Cover := .fork 3 4 bb9_1820 bb9_1825
theorem cbb9_1819 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 11) 4 2) bb9_1819=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1820,cbb9_1825⟩
def bb9_1818 : Cover := .fork 4 2 bb9_1819 bb9_1826
theorem cbb9_1818 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 11) bb9_1818=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1819,cbb9_1826⟩
def bb9_1808 : Cover := .fork 3 3 bb9_1809 bb9_1818
theorem cbb9_1808 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) 0 11) bb9_1808=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1809,cbb9_1818⟩
def bb9_1833 : Cover := .fork 1 11 bb9_1834 bb9_1839
theorem cbb9_1833 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) 0 12) 15 1) 1 11) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) bb9_1833=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1834,cbb9_1839⟩
def bb9_1829 : Cover := .fork 1 10 bb9_1830 bb9_1833
theorem cbb9_1829 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) 0 12) 15 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) bb9_1829=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1830,cbb9_1833⟩
def bb9_1827 : Cover := .fork 15 0 bb9_1828 bb9_1829
theorem cbb9_1827 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) bb9_1827=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1828,cbb9_1829⟩
def bb9_1807 : Cover := .fork 0 11 bb9_1808 bb9_1827
theorem cbb9_1807 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) 4 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) bb9_1807=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1808,cbb9_1827⟩
def bb9_1785 : Cover := .fork 4 1 bb9_1786 bb9_1807
theorem cbb9_1785 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) 1 10) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) bb9_1785=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1786,cbb9_1807⟩
def bb9_1737 : Cover := .fork 1 9 bb9_1738 bb9_1785
theorem cbb9_1737 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 11) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) bb9_1737=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1738,cbb9_1785⟩
def bb9_1645 : Cover := .fork 0 10 bb9_1646 bb9_1737
theorem cbb9_1645 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 12) bb9_1645=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1646,cbb9_1737⟩
def bb9_1846 : Cover := .fork 2 4 bb9_1847 bb9_1850
theorem cbb9_1846 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 0 16) 0 14) 0 13) bb9_1846=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1847,cbb9_1850⟩
def bb9_1853 : Cover := .fork 2 4 bb9_1854 bb9_1857
theorem cbb9_1853 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 0 16) 0 14) bb9_1853=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1854,cbb9_1857⟩
def bb9_1845 : Cover := .fork 0 13 bb9_1846 bb9_1853
theorem cbb9_1845 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 0 16) 0 14) bb9_1845=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1846,cbb9_1853⟩
def bb9_1861 : Cover := .fork 2 4 bb9_1862 bb9_1865
theorem cbb9_1861 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 0 16) 0 15) bb9_1861=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1862,cbb9_1865⟩
def bb9_1868 : Cover := .fork 2 4 bb9_1869 bb9_1872
theorem cbb9_1868 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 0 15) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 0 16) bb9_1868=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1869,cbb9_1872⟩
def bb9_1860 : Cover := .fork 0 15 bb9_1861 bb9_1868
theorem cbb9_1860 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 0 16) bb9_1860=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1861,cbb9_1868⟩
def bb9_1844 : Cover := .fork 0 14 bb9_1845 bb9_1860
theorem cbb9_1844 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 0 16) bb9_1844=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1845,cbb9_1860⟩
def bb9_1876 : Cover := .fork 3 1 bb9_1877 bb9_1882
theorem cbb9_1876 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 0 17) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) 2 3) bb9_1876=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1877,cbb9_1882⟩
def bb9_1885 : Cover := .fork 3 1 bb9_1886 bb9_1891
theorem cbb9_1885 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 0 17) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) bb9_1885=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1886,cbb9_1891⟩
def bb9_1875 : Cover := .fork 2 3 bb9_1876 bb9_1885
theorem cbb9_1875 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 0 17) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) bb9_1875=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1876,cbb9_1885⟩
def bb9_1843 : Cover := .fork 0 16 bb9_1844 bb9_1875
theorem cbb9_1843 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 1 8) bb9_1843=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1844,cbb9_1875⟩
def bb9_1897 : Cover := .fork 2 2 bb9_1898 bb9_1903
theorem cbb9_1897 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 9) 0 18) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 2 4) bb9_1897=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1898,cbb9_1903⟩
def bb9_1893 : Cover := .fork 0 17 bb9_1894 bb9_1897
theorem cbb9_1893 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) 2 4) bb9_1893=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1894,cbb9_1897⟩
def bb9_1904 : Cover := .fork 2 6 bb9_1905 bb9_1910
theorem cbb9_1904 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 9) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) bb9_1904=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1905,cbb9_1910⟩
def bb9_1892 : Cover := .fork 2 4 bb9_1893 bb9_1904
theorem cbb9_1892 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) bb9_1892=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1893,cbb9_1904⟩
def bb9_1842 : Cover := .fork 1 8 bb9_1843 bb9_1892
theorem cbb9_1842 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 2) bb9_1842=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1843,cbb9_1892⟩
def bb9_1918 : Cover := .fork 2 5 bb9_1919 bb9_1922
theorem cbb9_1918 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 3) 1 8) 0 15) bb9_1918=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1919,cbb9_1922⟩
def bb9_1926 : Cover := .fork 0 17 bb9_1927 bb9_1932
theorem cbb9_1926 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 3) 1 8) 4 1) bb9_1926=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1927,cbb9_1932⟩
def bb9_1925 : Cover := .fork 4 1 bb9_1926 bb9_1933
theorem cbb9_1925 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) 0 16) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 3) 1 8) bb9_1925=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1926,cbb9_1933⟩
def bb9_1917 : Cover := .fork 0 15 bb9_1918 bb9_1925
theorem cbb9_1917 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 3) 1 8) bb9_1917=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1918,cbb9_1925⟩
def bb9_1940 : Cover := .fork 4 1 bb9_1941 bb9_1946
theorem cbb9_1940 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) 1 9) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 3) bb9_1940=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1941,cbb9_1946⟩
def bb9_1934 : Cover := .fork 2 4 bb9_1935 bb9_1940
theorem cbb9_1934 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 3) bb9_1934=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1935,cbb9_1940⟩
def bb9_1916 : Cover := .fork 1 8 bb9_1917 bb9_1934
theorem cbb9_1916 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 3 3) bb9_1916=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1917,cbb9_1934⟩
def bb9_1948 : Cover := .fork 0 14 bb9_1949 bb9_1954
theorem cbb9_1948 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) 2 5) bb9_1948=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1949,cbb9_1954⟩
def bb9_1947 : Cover := .fork 2 5 bb9_1948 bb9_1955
theorem cbb9_1947 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) bb9_1947=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1948,cbb9_1955⟩
def bb9_1915 : Cover := .fork 3 3 bb9_1916 bb9_1947
theorem cbb9_1915 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 3 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) bb9_1915=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1916,cbb9_1947⟩
def bb9_1841 : Cover := .fork 3 2 bb9_1842 bb9_1915
theorem cbb9_1841 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 1 9) bb9_1841=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1842,cbb9_1915⟩
def bb9_1967 : Cover := .fork 3 1 bb9_1968 bb9_1973
theorem cbb9_1967 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 14) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 3 2) 1 11) bb9_1967=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1968,cbb9_1973⟩
def bb9_1965 : Cover := .fork 17 0 bb9_1966 bb9_1967
theorem cbb9_1965 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 14) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 3 2) 1 11) bb9_1965=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1966,cbb9_1967⟩
def bb9_1974 : Cover := .fork 2 3 bb9_1975 bb9_1980
theorem cbb9_1974 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 14) 1 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 3 2) bb9_1974=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1975,cbb9_1980⟩
def bb9_1964 : Cover := .fork 1 11 bb9_1965 bb9_1974
theorem cbb9_1964 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) 0 14) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 3 2) bb9_1964=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1965,cbb9_1974⟩
def bb9_1958 : Cover := .fork 0 13 bb9_1959 bb9_1964
theorem cbb9_1958 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 0 13) 1 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 5 1) 0 14) 3 2) bb9_1958=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1959,cbb9_1964⟩

end
end KiwiLean.S0047.BaseCert
