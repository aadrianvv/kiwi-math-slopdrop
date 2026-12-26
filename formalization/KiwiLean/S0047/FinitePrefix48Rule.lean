import KiwiLean.S0047.FinitePrefix48Band
import KiwiLean.S0047.FinitePrefixTree
import KiwiLean.S0047.FinitePrefixBandRank

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
set_option maxHeartbeats 1500000

def test {a : ℕ} {l : List ℕ} (h : a::l ∈ choices) : Plan :=
  .rule ⟨38,bandCheck loads (a::l),band_sound (choices_ok h)⟩

def reserve0 := test (a:=6) (l:=[6]) (by decide)
def reserve1 := test (a:=5) (l:=[3,3,1]) (by decide)
def reserve2 := test (a:=6) (l:=[3,3]) (by decide)
def reserve3 := test (a:=6) (l:=[2,2,2]) (by decide)

#print axioms reserve3
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
