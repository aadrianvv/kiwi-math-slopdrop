import KiwiLean.S0047.FiniteTenPairing
namespace KiwiLean.S0047
/-- A compact untrusted hint store. A failed search is harmless because hints used for a source
are checked against its real character; target lookup yields only a proposed prefix length. -/
def hintSearch (a : Array (ℕ × ℤ)) (key : ℕ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | f+1, l, r => if l < r then
      let m := (l+r)/2
      let w := a[m]?.getD (0,0)
      if w.1 = key then w.2 else if key < w.1 then hintSearch a key f l m
      else hintSearch a key f (m+1) r
    else 0

def hintValue (a : Array (ℕ × ℤ)) (v : List ℕ) : ℤ := hintSearch a (tenPartCode v) a.size 0 a.size
end KiwiLean.S0047
