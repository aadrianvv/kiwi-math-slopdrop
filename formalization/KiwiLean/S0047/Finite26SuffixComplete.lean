import KiwiLean.S0047.Finite26SuffixAllSource
import KiwiLean.S0047.Finite26SuffixBlock0
import KiwiLean.S0047.Finite26SuffixBlock1
import KiwiLean.S0047.Finite26SuffixBlock2
import KiwiLean.S0047.Finite26SuffixBlock3
import KiwiLean.S0047.Finite26SuffixBlock4
import KiwiLean.S0047.Finite26SuffixBlock5
import KiwiLean.S0047.Finite26SuffixBlock6
import KiwiLean.S0047.Finite26SuffixBlock7
import KiwiLean.S0047.Finite26SuffixBlock8
import KiwiLean.S0047.Finite26SuffixBlock9
import KiwiLean.S0047.Finite26SuffixBlock10
import KiwiLean.S0047.Finite26SuffixBlock11
import KiwiLean.S0047.Finite26SuffixBlock12
import KiwiLean.S0047.Finite26SuffixBlock13
import KiwiLean.S0047.Finite26SuffixBlock14
import KiwiLean.S0047.Finite26SuffixBlock15
import KiwiLean.S0047.Finite26SuffixBlock16
import KiwiLean.S0047.Finite26SuffixBlock17
import KiwiLean.S0047.Finite26SuffixBlock18
import KiwiLean.S0047.Finite26SuffixBlock19
import KiwiLean.S0047.Finite26SuffixBlock20
import KiwiLean.S0047.Finite26SuffixBlock21
import KiwiLean.S0047.Finite26SuffixBlock22
import KiwiLean.S0047.Finite26SuffixBlock23
import KiwiLean.S0047.Finite26SuffixBlock24
import KiwiLean.S0047.Finite26SuffixBlock25
import KiwiLean.S0047.Finite26SuffixBlock26
import KiwiLean.S0047.Finite26SuffixBlock27
import KiwiLean.S0047.Finite26SuffixBlock28
import KiwiLean.S0047.Finite26SuffixBlock29
import KiwiLean.S0047.Finite26SuffixBlock30
import KiwiLean.S0047.Finite26SuffixBlock31
import KiwiLean.S0047.Finite26SuffixBlock32
import KiwiLean.S0047.Finite26SuffixBlock33
import KiwiLean.S0047.Finite26SuffixBlock34
import KiwiLean.S0047.Finite26SuffixBlock35
import KiwiLean.S0047.Finite26SuffixBlock36
import KiwiLean.S0047.Finite26SuffixBlock37
import KiwiLean.S0047.Finite26SuffixBlock38
import KiwiLean.S0047.Finite26SuffixBlock39
import KiwiLean.S0047.Finite26SuffixBlock40
import KiwiLean.S0047.Finite26SuffixBlock41
import KiwiLean.S0047.Finite26SuffixBlock42
import KiwiLean.S0047.Finite26SuffixBlock43
import KiwiLean.S0047.Finite26SuffixBlock44
import KiwiLean.S0047.Finite26SuffixBlock45
import KiwiLean.S0047.Finite26SuffixBlock46
import KiwiLean.S0047.Finite26SuffixBlock47
import KiwiLean.S0047.Finite26SuffixBlock48
import KiwiLean.S0047.Finite26SuffixBlock49
import KiwiLean.S0047.Finite26SuffixBlock50
import KiwiLean.S0047.Finite26SuffixBlock51
import KiwiLean.S0047.Finite26SuffixBlock52
import KiwiLean.S0047.Finite26SuffixBlock53
import KiwiLean.S0047.Finite26SuffixBlock54
import KiwiLean.S0047.Finite26SuffixBlock55
import KiwiLean.S0047.Finite26SuffixBlock56
import KiwiLean.S0047.Finite26SuffixBlock57
import KiwiLean.S0047.Finite26SuffixBlock58
import KiwiLean.S0047.Finite26SuffixBlock59
import KiwiLean.S0047.Finite26SuffixBlock60
import KiwiLean.S0047.Finite26SuffixBlock61
import KiwiLean.S0047.Finite26SuffixBlock62
import KiwiLean.S0047.Finite26SuffixBlock63
import KiwiLean.S0047.Finite26SuffixBlock64
import KiwiLean.S0047.Finite26SuffixBlock65
import KiwiLean.S0047.Finite26SuffixBlock66
import KiwiLean.S0047.Finite26SuffixBlock67

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem all_tr : ((NativeWeights.quickPartitionRows 26 26).drop 287).all (targetFor NativeChars.directEndpoint) = true := by
  rw [←fitted_eq,cover]
  simp only [List.all_append,slab_tr0,slab_tr1,slab_tr2,slab_tr3,slab_tr4,slab_tr5,slab_tr6,slab_tr7,slab_tr8,slab_tr9,slab_tr10,slab_tr11,slab_tr12,slab_tr13,slab_tr14,slab_tr15,slab_tr16,slab_tr17,slab_tr18,slab_tr19,slab_tr20,slab_tr21,slab_tr22,slab_tr23,slab_tr24,slab_tr25,slab_tr26,slab_tr27,slab_tr28,slab_tr29,slab_tr30,slab_tr31,slab_tr32,slab_tr33,slab_tr34,slab_tr35,slab_tr36,slab_tr37,slab_tr38,slab_tr39,slab_tr40,slab_tr41,slab_tr42,slab_tr43,slab_tr44,slab_tr45,slab_tr46,slab_tr47,slab_tr48,slab_tr49,slab_tr50,slab_tr51,slab_tr52,slab_tr53,slab_tr54,slab_tr55,slab_tr56,slab_tr57,slab_tr58,slab_tr59,slab_tr60,slab_tr61,slab_tr62,slab_tr63,slab_tr64,slab_tr65,slab_tr66,slab_tr67,Bool.and_true]

#print axioms all_src
#print axioms all_tr

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
