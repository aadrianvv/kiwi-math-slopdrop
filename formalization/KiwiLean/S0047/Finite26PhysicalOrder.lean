import KiwiLean.S0047.Finite26PhysicalBookSorted
import KiwiLean.S0047.Finite26PhysicalBookValid0
import KiwiLean.S0047.Finite26PhysicalBookValid12
import KiwiLean.S0047.Finite26PhysicalBookValid24
import KiwiLean.S0047.Finite26PhysicalBookValid36
import KiwiLean.S0047.Finite26PhysicalBookValid48
import KiwiLean.S0047.Finite26PhysicalBookValid60
import KiwiLean.S0047.Finite26PhysicalBookValid72
import KiwiLean.S0047.Finite26PhysicalBookValid84
import KiwiLean.S0047.Finite26PhysicalBookValid96
import KiwiLean.S0047.Finite26PhysicalBookValid108
import KiwiLean.S0047.Finite26PhysicalBookValid120
import KiwiLean.S0047.Finite26PhysicalBookValid132
import KiwiLean.S0047.Finite26PhysicalBookValid144
import KiwiLean.S0047.Finite26PhysicalBookValid156
import KiwiLean.S0047.Finite26PhysicalBookValid168
import KiwiLean.S0047.Finite26PhysicalBookValid180
import KiwiLean.S0047.Finite26PhysicalBookValid192
import KiwiLean.S0047.Finite26PhysicalBookValid204
import KiwiLean.S0047.Finite26PhysicalBookValid216
import KiwiLean.S0047.Finite26PhysicalBookValid228
import KiwiLean.S0047.Finite26PhysicalBookValid240
import KiwiLean.S0047.Finite26PhysicalBookValid252
import KiwiLean.S0047.Finite26PhysicalBookValid264
import KiwiLean.S0047.Finite26PhysicalBookValid276
import KiwiLean.S0047.Finite26PhysicalBookValid288

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

/-- Actual distinct class representatives, both signed values, and class sizes. -/
theorem checked : PhysicalList.Checked 26 NativeWeights.X book := by
  apply PhysicalList.checked_of_sort _ orderedRecords
  have h298 : (book.drop 298).all validRecord = true := by decide +kernel
  have h288 : (book.drop 288).all validRecord = true :=
    stitchRecords book validRecord 288 10 validFrom288 h298
  have h276 : (book.drop 276).all validRecord = true :=
    stitchRecords book validRecord 276 12 validFrom276 h288
  have h264 : (book.drop 264).all validRecord = true :=
    stitchRecords book validRecord 264 12 validFrom264 h276
  have h252 : (book.drop 252).all validRecord = true :=
    stitchRecords book validRecord 252 12 validFrom252 h264
  have h240 : (book.drop 240).all validRecord = true :=
    stitchRecords book validRecord 240 12 validFrom240 h252
  have h228 : (book.drop 228).all validRecord = true :=
    stitchRecords book validRecord 228 12 validFrom228 h240
  have h216 : (book.drop 216).all validRecord = true :=
    stitchRecords book validRecord 216 12 validFrom216 h228
  have h204 : (book.drop 204).all validRecord = true :=
    stitchRecords book validRecord 204 12 validFrom204 h216
  have h192 : (book.drop 192).all validRecord = true :=
    stitchRecords book validRecord 192 12 validFrom192 h204
  have h180 : (book.drop 180).all validRecord = true :=
    stitchRecords book validRecord 180 12 validFrom180 h192
  have h168 : (book.drop 168).all validRecord = true :=
    stitchRecords book validRecord 168 12 validFrom168 h180
  have h156 : (book.drop 156).all validRecord = true :=
    stitchRecords book validRecord 156 12 validFrom156 h168
  have h144 : (book.drop 144).all validRecord = true :=
    stitchRecords book validRecord 144 12 validFrom144 h156
  have h132 : (book.drop 132).all validRecord = true :=
    stitchRecords book validRecord 132 12 validFrom132 h144
  have h120 : (book.drop 120).all validRecord = true :=
    stitchRecords book validRecord 120 12 validFrom120 h132
  have h108 : (book.drop 108).all validRecord = true :=
    stitchRecords book validRecord 108 12 validFrom108 h120
  have h96 : (book.drop 96).all validRecord = true :=
    stitchRecords book validRecord 96 12 validFrom96 h108
  have h84 : (book.drop 84).all validRecord = true :=
    stitchRecords book validRecord 84 12 validFrom84 h96
  have h72 : (book.drop 72).all validRecord = true :=
    stitchRecords book validRecord 72 12 validFrom72 h84
  have h60 : (book.drop 60).all validRecord = true :=
    stitchRecords book validRecord 60 12 validFrom60 h72
  have h48 : (book.drop 48).all validRecord = true :=
    stitchRecords book validRecord 48 12 validFrom48 h60
  have h36 : (book.drop 36).all validRecord = true :=
    stitchRecords book validRecord 36 12 validFrom36 h48
  have h24 : (book.drop 24).all validRecord = true :=
    stitchRecords book validRecord 24 12 validFrom24 h36
  have h12 : (book.drop 12).all validRecord = true :=
    stitchRecords book validRecord 12 12 validFrom12 h24
  have h0 : (book.drop 0).all validRecord = true :=
    stitchRecords book validRecord 0 12 validFrom0 h12
  exact h0

#print axioms checked

end
end KiwiLean.S0047.FiniteAtlas26.Physical
