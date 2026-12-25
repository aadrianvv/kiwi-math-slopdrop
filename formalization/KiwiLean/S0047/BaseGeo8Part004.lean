import KiwiLean.S0047.CyclicNumericCore
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb8_0584 : Cover := (.four [4,3,3,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_0584 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 15 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 7 1) 18 0) bb8_0584=true := by decide +kernel
def bb8_0586 : Cover := (.kernel 2 [7,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [7,4,4,4,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_0586 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 15 1) 18 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 7 1) 1 4) bb8_0586=true := by decide +kernel
def bb8_0589 : Cover := (.four [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_0589 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 15 1) 18 1) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 7 1) 4 1) 21 0) bb8_0589=true := by decide +kernel
def bb8_0590 : Cover := (.fork 1 5 (.kernel 2 [7,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [7,5,5,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 1 6 (.kernel 2 [7,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [7,6,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])))
theorem cbb8_0590 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 15 1) 18 1) 1 5) 21 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 7 1) 4 1) bb8_0590=true := by decide +kernel
def bb8_0595 : Cover := (.fork 1 5 (.kernel 2 [7,5,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [7,5,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 19 0 (.four [5,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])))
theorem cbb8_0595 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 15 1) 18 1) 1 5) 4 2) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 7 1) bb8_0595=true := by decide +kernel
def bb8_0604 : Cover := (.fork 1 4 (.kernel 3 [7,2,2,2,2,2,2,2,1,1,1,1,1,1] [7,4,4,3,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 5 2 (.kernel 2 [7,5,2,2,2,2,2,2,1,1,1,1,1,1,1] [7,5,5,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,3,3,3,1,1,1,1,1,1,1,1])))
theorem cbb8_0604 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 1 5) 8 1) 3 3) bb8_0604=true := by decide +kernel
def bb8_0610 : Cover := (.fork 2 4 (.fork 1 4 (.kernel 3 [7,4,4,4,2,2,2,2,1,1,1,1,1] [7,4,4,4,3,3,3,3,1,1,1,1,1,1,1,1,1]) (.four [4,3,3,3,1,1,1,1,1,1,1,1])) (.four [5,3,3,3,1,1,1,1,1,1,1]))
theorem cbb8_0610 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 1 5) 8 1) 4 3) bb8_0610=true := by decide +kernel
def bb8_0615 : Cover := (.fork 6 2 (.four [6,4,2,2,1,1,1,1,1,1,1]) (.four [5,4,4,3,1,1,1,1,1]))
theorem cbb8_0615 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 3 4) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 1 5) 8 1) bb8_0615=true := by decide +kernel
def bb8_0619 : Cover := (.kernel 4 [7,2,2,2,2,2,2,2,2,1,1] [7,4,4,4,4,4,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem cbb8_0619 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 1 5) 1 4) bb8_0619=true := by decide +kernel
def bb8_0621 : Cover := (.fork 5 2 (.kernel 3 [7,5,2,2,2,2,2,2,2,1,1,1,1,1] [7,5,5,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [3,3,3,3,3,1,1,1,1,1,1]))
theorem cbb8_0621 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 8 2) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 1 5) 3 3) bb8_0621=true := by decide +kernel
def bb8_0624 : Cover := (.fork 2 4 (.fork 4 3 (.four [4,3,3,3,2,1,1,1,1,1,1]) (.four [6,4,3,2,2,1,1,1,1])) (.four [6,3,3,2,2,1,1,1,1,1]))
theorem cbb8_0624 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 8 2) 1 5) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 1 5) bb8_0624=true := by decide +kernel
def bb8_0633 : Cover := (.fork 2 3 (.kernel 2 [7,6,2,2,2,2,2,2,1,1,1,1,1,1,1,1] [7,6,3,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [6,2,2,2,1,1,1,1,1,1,1,1,1]))
theorem cbb8_0633 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 2 4) 5 2) 1 6) 8 1) bb8_0633=true := by decide +kernel
def bb8_0636 : Cover := (.fork 2 3 (.kernel 2 [7,6,2,2,2,2,2,2,2,1,1,1,1,1,1] [7,6,3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.four [6,2,2,2,2,1,1,1,1,1,1,1]))
theorem cbb8_0636 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 1 6) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 2 4) 5 2) 1 6) bb8_0636=true := by decide +kernel
def bb8_0640 : Cover := (.fork 2 3 (.four [5,2,2,2,1,1,1,1,1,1,1,1,1,1]) (.four [7,2,2,2,1,1,1,1,1,1,1,1]))
theorem cbb8_0640 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 1 6) 1 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 2 4) 5 2) 8 1) bb8_0640=true := by decide +kernel
def bb8_0643 : Cover := (.fork 2 3 (.four [5,2,2,2,2,1,1,1,1,1,1,1,1]) (.four [7,2,2,2,2,1,1,1,1,1,1]))
theorem cbb8_0643 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 1 6) 1 7) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 2 4) 5 2) bb8_0643=true := by decide +kernel
def bb8_0646 : Cover := (.fork 6 2 (.four [5,4,2,2,2,1,1,1,1,1,1]) (.four [4,3,3,3,3,1,1,1,1,1]))
theorem cbb8_0646 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 1 6) 5 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 2 4) bb8_0646=true := by decide +kernel
def bb8_0651 : Cover := (.fork 2 5 (.fork 5 2 (.four [6,2,2,2,2,1,1,1,1,1,1,1]) (.four [6,3,3,3,2,1,1,1,1])) (.four [5,3,3,2,2,1,1,1,1,1,1]))
theorem cbb8_0651 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 1 6) 2 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 3 3) 1 6) bb8_0651=true := by decide +kernel
def bb8_0656 : Cover := (.four [5,3,3,2,2,1,1,1,1,1,1])
theorem cbb8_0656 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 1 6) 2 5) 1 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) 3 3) bb8_0656=true := by decide +kernel
def bb8_0657 : Cover := (.four [6,3,3,2,2,1,1,1,1,1])
theorem cbb8_0657 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 1 6) 2 5) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 9 1) bb8_0657=true := by decide +kernel
def bb8_0661 : Cover := (.four [3,2,2,2,2,2,2,2,2,2])
theorem cbb8_0661 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 2 3) 14 0) 5 2) bb8_0661=true := by decide +kernel
def bb8_0662 : Cover := (.fork 1 4 (.kernel 3 [7,3,3,3,3,3,2,2,2,2,1] [7,4,3,3,3,3,3,3,3,3,2,2,2,1]) (.fork 1 5 (.kernel 3 [7,5,3,3,3,3,2,2,2,2,1] [7,5,3,3,3,3,3,3,3,2,2,2,1,1]) (.four [4,3,3,3,2,2,2,1,1])))
theorem cbb8_0662 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 9 2) 5 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 2 3) 14 0) bb8_0662=true := by decide +kernel
def bb8_0668 : Cover := (.kernel 2 [7,2,2,2,2,2,2,2,2,2,1,1,1,1,1] [7,3,3,3,3,3,3,2,2,2,2,2,2,2,2,1,1,1,1,1,1])
theorem cbb8_0668 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 9 2) 14 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 2 3) 1 3) bb8_0668=true := by decide +kernel
def bb8_0669 : Cover := (.fork 1 4 (.kernel 2 [7,4,2,2,2,2,2,2,2,2,1,1,1,1,1] [7,4,3,3,3,3,2,2,2,2,2,2,2,2,1,1,1,1,1]) (.fork 1 5 (.kernel 2 [7,5,2,2,2,2,2,2,2,2,1,1,1,1,1] [7,5,3,3,3,2,2,2,2,2,2,2,2,1,1,1,1,1]) (.four [2,2,2,2,2,2,2,2,1,1,1,1,1])))
theorem cbb8_0669 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 9 2) 14 1) 1 4) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 2 3) bb8_0669=true := by decide +kernel
def bb8_0676 : Cover := (.fork 13 0 (.four [5,2,2,2,2,2,2,2,2]) (.fork 1 4 (.kernel 3 [7,4,4,2,2,2,2,2,2,2,1,1,1,1] [7,4,4,4,2,2,2,2,2,2,2,2,2,1,1,1,1]) (.four [3,2,2,2,2,2,2,2,1,1,1,1])))
theorem cbb8_0676 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 9 2) 2 4) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 4 2) 2 4) bb8_0676=true := by decide +kernel
def bb8_0681 : Cover := (.four [4,2,2,2,2,2,2,2,1,1,1])
theorem cbb8_0681 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 9 2) 2 4) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) 4 2) bb8_0681=true := by decide +kernel
def bb8_0682 : Cover := (.fork 5 2 (.four [4,2,2,2,2,2,2,2,1,1,1]) (.fork 1 4 (.kernel 3 [7,4,4,3,3,3,2,2,2,2,1] [7,4,4,4,4,4,3,3,3,2,2,2,1,1]) (.four [4,3,3,3,2,2,2,1,1])))
theorem cbb8_0682 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 7 2) 9 2) 2 4) 4 3) (upperCut (upperCut (fun _=>tri 8) 0 8) 0 7) bb8_0682=true := by decide +kernel
def bb8_0693 : Cover := (.four [5,3,3,2,2,2,2,2])
theorem cbb8_0693 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) 1 5) 6 2) 12 0) bb8_0693=true := by decide +kernel
def bb8_0694 : Cover := (.fork 1 4 (.four [4,3,2,2,2,2,2,2,2]) (.fork 4 2 (.four [5,2,2,2,2,2,2,2,2]) (.four [5,3,3,2,2,2,2,1,1])))
theorem cbb8_0694 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) 1 5) 6 2) bb8_0694=true := by decide +kernel
def bb8_0700 : Cover := (.four [5,3,3,3,3,1,1,1,1])
theorem cbb8_0700 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 6 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) 1 5) 9 1) bb8_0700=true := by decide +kernel
def bb8_0702 : Cover := (.four [4,3,3,2,2,2,2,2,1])
theorem cbb8_0702 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 6 3) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) 1 5) 7 2) bb8_0702=true := by decide +kernel
def bb8_0705 : Cover := (.four [4,3,3,3,2,2,2,1,1])
theorem cbb8_0705 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 6 3) 9 2) 7 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) 1 5) 1 3) 8 2) bb8_0705=true := by decide +kernel
def bb8_0706 : Cover := (.fork 9 2 (.fork 10 1 (.four [5,3,3,3,3,2,1,1]) (.one [3,3,3,3,3,3,3,3,2,2])) (.four [5,3,3,3,3,3,1]))
theorem cbb8_0706 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 6 3) 9 2) 7 3) 8 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) 1 5) 1 3) bb8_0706=true := by decide +kernel
def bb8_0712 : Cover := (.fork 2 3 (.fork 8 2 (.four [5,3,3,3,2,2,2,1]) (.four [6,3,3,3,3,2,1])) (.four [7,3,3,3,2,2,1]))
theorem cbb8_0712 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 6 3) 9 2) 7 3) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) 1 5) 1 4) bb8_0712=true := by decide +kernel
def bb8_0717 : Cover := (.four [7,3,3,3,2,2,1])
theorem cbb8_0717 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 6 3) 9 2) 7 3) 1 4) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) 1 5) bb8_0717=true := by decide +kernel
def bb8_0720 : Cover := (.fork 5 2 (.four [5,2,2,2,2,2,2,2,2]) (.four [4,3,3,3,2,2,2,1,1]))
theorem cbb8_0720 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) 2 4) 2 3) bb8_0720=true := by decide +kernel
def bb8_0723 : Cover := (.fork 5 2 (.four [5,3,2,2,2,2,2,2,1]) (.four [5,3,3,3,2,2,1,1,1]))
theorem cbb8_0723 : checkTree 8 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 0 7) 0 8) 1 6) 2 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 8) 0 8) 13 0) 3 3) 1 6) 2 4) bb8_0723=true := by decide +kernel

end
end KiwiLean.S0047.BaseCert
