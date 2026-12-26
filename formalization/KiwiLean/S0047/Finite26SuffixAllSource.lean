import KiwiLean.S0047.Finite26SuffixCorrect
import KiwiLean.S0047.Finite26SuffixBlock0
import KiwiLean.S0047.Finite26SuffixBlock1
import KiwiLean.S0047.Finite26SuffixBlock2
import KiwiLean.S0047.Finite26SuffixBlock3
import KiwiLean.S0047.Finite26SuffixSourcePack0
import KiwiLean.S0047.Finite26SuffixSourcePack1
import KiwiLean.S0047.Finite26SuffixSourcePack2
import KiwiLean.S0047.Finite26SuffixSourcePack3
import KiwiLean.S0047.Finite26SuffixSourcePack4
import KiwiLean.S0047.Finite26SuffixSourcePack5
import KiwiLean.S0047.Finite26SuffixSourcePack6
import KiwiLean.S0047.Finite26SuffixSourcePack7

namespace KiwiLean.S0047.FiniteAtlas26.NativeSuffix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cover : (NativeWeights.quickPartitionRows 26 26).drop 287 = slab0 ++ slab1 ++ slab2 ++ slab3 ++ slab4 ++ slab5 ++ slab6 ++ slab7 ++ slab8 ++ slab9 ++ slab10 ++ slab11 ++ slab12 ++ slab13 ++ slab14 ++ slab15 ++ slab16 ++ slab17 ++ slab18 ++ slab19 ++ slab20 ++ slab21 ++ slab22 ++ slab23 ++ slab24 ++ slab25 ++ slab26 ++ slab27 ++ slab28 ++ slab29 ++ slab30 ++ slab31 ++ slab32 ++ slab33 ++ slab34 ++ slab35 ++ slab36 ++ slab37 ++ slab38 ++ slab39 ++ slab40 ++ slab41 ++ slab42 ++ slab43 ++ slab44 ++ slab45 ++ slab46 ++ slab47 ++ slab48 ++ slab49 ++ slab50 ++ slab51 ++ slab52 ++ slab53 ++ slab54 ++ slab55 ++ slab56 ++ slab57 ++ slab58 ++ slab59 ++ slab60 ++ slab61 ++ slab62 ++ slab63 ++ slab64 ++ slab65 ++ slab66 ++ slab67 := by decide +kernel

theorem all_src : ((NativeWeights.quickPartitionRows 26 26).drop 287).all (sourceFor NativeChars.directEndpoint) = true := by
  rw [←fitted_eq,cover]
  simp only [List.all_append,slab_src0,slab_src1,slab_src2,slab_src3,slab_src4,slab_src5,slab_src6,slab_src7,slab_src8,slab_src9,slab_src10,slab_src11,slab_src12,slab_src13,slab_src14,slab_src15,slab_src16,slab_src17,slab_src18,slab_src19,slab_src20,slab_src21,slab_src22,slab_src23,slab_src24,slab_src25,slab_src26,slab_src27,slab_src28,slab_src29,slab_src30,slab_src31,slab_src32,slab_src33,slab_src34,slab_src35,slab_src36,slab_src37,slab_src38,slab_src39,slab_src40,slab_src41,slab_src42,slab_src43,slab_src44,slab_src45,slab_src46,slab_src47,slab_src48,slab_src49,slab_src50,slab_src51,slab_src52,slab_src53,slab_src54,slab_src55,slab_src56,slab_src57,slab_src58,slab_src59,slab_src60,slab_src61,slab_src62,slab_src63,slab_src64,slab_src65,slab_src66,slab_src67,Bool.and_true]

#print axioms all_src

end
end KiwiLean.S0047.FiniteAtlas26.NativeSuffix
