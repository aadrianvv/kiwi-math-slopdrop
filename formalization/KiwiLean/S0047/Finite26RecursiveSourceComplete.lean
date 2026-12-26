import KiwiLean.S0047.Finite26RecursiveSourceCorrect
import KiwiLean.S0047.Finite26RecursiveSourceReads0
import KiwiLean.S0047.Finite26RecursiveSourceReads1
import KiwiLean.S0047.Finite26RecursiveSourceReads2
import KiwiLean.S0047.Finite26RecursiveSourceReads3
import KiwiLean.S0047.Finite26RecursiveSourceReads4
import KiwiLean.S0047.Finite26RecursiveSourceReads5
import KiwiLean.S0047.Finite26RecursiveSourceReads6
import KiwiLean.S0047.Finite26RecursiveSourceReads7
import KiwiLean.S0047.Finite26RecursiveSourceReads8
import KiwiLean.S0047.Finite26RecursiveSourceReads9
import KiwiLean.S0047.Finite26RecursiveSourceReads10
import KiwiLean.S0047.Finite26RecursiveSourceReads11
import KiwiLean.S0047.Finite26RecursiveSourceReads12
import KiwiLean.S0047.Finite26RecursiveSourceReads13
import KiwiLean.S0047.Finite26RecursiveSourceReads14
import KiwiLean.S0047.Finite26RecursiveSourceReads15
import KiwiLean.S0047.Finite26RecursiveSourceReads16
import KiwiLean.S0047.Finite26RecursiveSourceReads17
import KiwiLean.S0047.Finite26RecursiveSourceReads18
import KiwiLean.S0047.Finite26RecursiveSourceReads19
import KiwiLean.S0047.Finite26RecursiveSourceReads20
import KiwiLean.S0047.Finite26RecursiveSourceReads21
import KiwiLean.S0047.Finite26RecursiveSourceReads22
import KiwiLean.S0047.Finite26RecursiveSourceReads23
import KiwiLean.S0047.Finite26RecursiveSourceReads24
import KiwiLean.S0047.Finite26RecursiveSourceReads25
import KiwiLean.S0047.Finite26RecursiveSourceReads26
import KiwiLean.S0047.Finite26RecursiveSourceReads27
import KiwiLean.S0047.Finite26RecursiveSourceReads28
import KiwiLean.S0047.Finite26RecursiveSourceReads29
import KiwiLean.S0047.Finite26RecursiveSourceReads30
import KiwiLean.S0047.Finite26RecursiveSourceReads31
import KiwiLean.S0047.Finite26RecursiveSourceReads32
import KiwiLean.S0047.Finite26RecursiveSourceReads33
import KiwiLean.S0047.Finite26RecursiveSourceReads34
import KiwiLean.S0047.Finite26RecursiveSourceReads35
import KiwiLean.S0047.Finite26RecursiveSourceReads36
import KiwiLean.S0047.Finite26RecursiveSourceReads37
import KiwiLean.S0047.Finite26RecursiveSourceReads38
import KiwiLean.S0047.Finite26RecursiveSourceReads39
import KiwiLean.S0047.Finite26RecursiveSourceReads40
import KiwiLean.S0047.Finite26RecursiveSourceReads41
import KiwiLean.S0047.Finite26RecursiveSourceReads42

namespace KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem prefix_all (hprior : NativeSuffix.fitted = NativeChars.directEndpoint) :
    ((NativeWeights.quickPartitionRows 26 26).take 287).all (NativeSuffix.sourceFor NativeChars.directEndpoint) = true := by
  have cover : (NativeWeights.quickPartitionRows 26 26).take 287 = prows0 ++ prows1 ++ prows2 ++ prows3 ++ prows4 ++ prows5 ++ prows6 ++ prows7 ++ prows8 ++ prows9 ++ prows10 ++ prows11 ++ prows12 ++ prows13 ++ prows14 ++ prows15 ++ prows16 ++ prows17 ++ prows18 ++ prows19 ++ prows20 ++ prows21 ++ prows22 ++ prows23 ++ prows24 ++ prows25 ++ prows26 ++ prows27 ++ prows28 ++ prows29 ++ prows30 ++ prows31 ++ prows32 ++ prows33 ++ prows34 ++ prows35 ++ prows36 ++ prows37 ++ prows38 ++ prows39 ++ prows40 ++ prows41 ++ prows42 ++ prows43 ++ prows44 ++ prows45 ++ prows46 ++ prows47 ++ prows48 ++ prows49 ++ prows50 ++ prows51 ++ prows52 ++ prows53 ++ prows54 ++ prows55 ++ prows56 ++ prows57 ++ prows58 ++ prows59 ++ prows60 ++ prows61 := by decide +kernel
  rw [←correct_with_prior hprior,cover]
  simp only [List.all_append,pcheck0,pcheck1,pcheck2,pcheck3,pcheck4,pcheck5,pcheck6,pcheck7,pcheck8,pcheck9,pcheck10,pcheck11,pcheck12,pcheck13,pcheck14,pcheck15,pcheck16,pcheck17,pcheck18,pcheck19,pcheck20,pcheck21,pcheck22,pcheck23,pcheck24,pcheck25,pcheck26,pcheck27,pcheck28,pcheck29,pcheck30,pcheck31,pcheck32,pcheck33,pcheck34,pcheck35,pcheck36,pcheck37,pcheck38,pcheck39,pcheck40,pcheck41,pcheck42,pcheck43,pcheck44,pcheck45,pcheck46,pcheck47,pcheck48,pcheck49,pcheck50,pcheck51,pcheck52,pcheck53,pcheck54,pcheck55,pcheck56,pcheck57,pcheck58,pcheck59,pcheck60,pcheck61,Bool.and_true]

#print axioms prefix_all

end
end KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo
