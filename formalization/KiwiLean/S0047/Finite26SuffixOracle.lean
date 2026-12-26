import KiwiLean.S0047.Finite26SuffixRows0
import KiwiLean.S0047.Finite26SuffixRows1

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def table : ℕ → Array NativeChars.MNEntry
  | 0 => tab0
  | 1 => tab1
  | 2 => tab2
  | 3 => tab3
  | 4 => tab4
  | 5 => tab5
  | 6 => tab6
  | 7 => tab7
  | 8 => tab8
  | 9 => tab9
  | 10 => tab10
  | 11 => tab11
  | 12 => tab12
  | 13 => tab13
  | 14 => tab14
  | 15 => tab15
  | _ => #[]

def bucket (u c : List ℕ) := ((NativeChars.tenPartCode u * 113 + NativeChars.tenPartCode c * 727) % 4093) % 16
def cache : NativeChars.MNCache := fun u c => NativeChars.indexedMN (table (bucket u c)) 11 u c
def fitted := NativeChars.EndpointOracle.read cache
def good (e : NativeChars.MNEntry) : Bool :=
  decide (NativeChars.EndpointOracle.step fitted e.shape e.cycles = e.value)

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
