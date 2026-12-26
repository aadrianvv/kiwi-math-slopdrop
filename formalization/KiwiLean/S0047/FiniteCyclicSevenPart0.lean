import KiwiLean.S0047.BaseSigned5_000
import KiwiLean.S0047.BaseSigned5_001
import KiwiLean.S0047.BaseSigned5_002
import KiwiLean.S0047.BaseSigned5_003
import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.BaseSigned5_005
import KiwiLean.S0047.BaseSigned6_001
import KiwiLean.S0047.BaseSigned6_002
import KiwiLean.S0047.BaseSigned6_004
import KiwiLean.S0047.FiniteCyclicSevenSeeds

namespace KiwiLean.S0047.BaseCert.Seven
noncomputable section
open OAI.Saxl Cut
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def tree6 : Cover := (.kernel 2 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [6,3,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem support6 : Supported 5 tree6 := trivial
theorem check6 : guardTree 7 exceptions startLo (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 7 1) 5 1) 1 3) tree6 = true :=
  by decide +kernel

def tree8 : Cover := (.kernel 2 [4,4,1,1,1,1,1,1,1,1,1,1,1,1] [5,5,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem support8 : Supported 5 tree8 := trivial
theorem check8 : guardTree 7 exceptions (lowerCut startLo 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 7 1) 5 1) 0 5) tree8 = true :=
  by decide +kernel

def tree11 : Cover := (.fork 2 1 (.fork 1 4 (.kernel 2 [6,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [6,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 1 5 (.kernel 2 [6,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [6,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1]))) (.fork 1 4 (.kernel 2 [6,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [6,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1])))
theorem support11 : Supported 5 tree11 := ⟨⟨trivial,⟨trivial,(fun | true=>bs5_0001 | false=>bs5_0002)⟩⟩,⟨trivial,(fun | true=>bs5_0001 | false=>bs5_0002)⟩⟩
theorem check11 : guardTree 7 exceptions (lowerCut (lowerCut startLo 1 4) 0 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 7 1) 5 1) 2 2) 3 1) tree11 = true :=
  by decide +kernel

def tree12 : Cover := (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem support12 : Supported 5 tree12 := (fun | true=>bs5_0001 | false=>bs5_0002)
theorem check12 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 1 4) 0 6) 3 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 7 1) 5 1) 2 2) tree12 = true :=
  by decide +kernel

def tree13 : Cover := (.fork 3 2 (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,1,1,1,1,1,1,1,1,1,1,1]))
theorem support13 : Supported 5 tree13 := ⟨(fun | true=>bs5_0001 | false=>bs5_0002),(fun | true=>bs5_0027 | false=>bs5_0028)⟩
theorem check13 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 1 4) 0 6) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 7 1) 5 1) tree13 = true :=
  by decide +kernel

def tree16 : Cover := (.fork 0 5 (.kernel 3 [3,3,3,3,2,2,1,1,1,1,1] [5,4,3,3,3,3,3,1,1,1,1,1,1,1]) (.fork 1 3 (.kernel 3 [6,3,3,3,2,2,1,1,1,1,1] [6,3,3,3,3,3,3,1,1,1,1,1,1,1]) (.fork 12 0 (.fork 11 0 (.four [5,3,3,1,1,1,1]) (.kernel 3 [6,4,3,3,3,2,1,1,1,1,1,1] [6,4,3,3,3,3,2,1,1,1,1,1])) (.kernel 2 [6,4,3,2,2,2,1,1,1,1,1,1,1] [6,4,3,3,3,2,2,1,1,1,1,1,1,1]))))
theorem support16 : Supported 5 tree16 := ⟨trivial,⟨trivial,⟨⟨(fun | true=>bs5_0070 | false=>bs5_0071),trivial⟩,trivial⟩⟩⟩
theorem check16 : guardTree 7 exceptions (lowerCut startLo 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 7 1) 14 0) 1 4) tree16 = true :=
  by decide +kernel

def tree17 : Cover := (.fork 4 2 (.four [4,2,2,1,1,1,1,1,1,1]) (.fork 10 0 (.four [5,4,3,1,1,1]) (.four [4,3,2,1,1,1,1,1,1])))
theorem support17 : Supported 5 tree17 := ⟨(fun | true=>bs5_0031 | false=>bs5_0032),⟨(fun | true=>bs5_0083 | false=>bs5_0084),(fun | true=>bs5_0037 | false=>bs5_0038)⟩⟩
theorem check17 : guardTree 7 exceptions (lowerCut (lowerCut startLo 5 2) 1 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 7 1) 14 0) tree17 = true :=
  by decide +kernel

def tree18 : Cover := (.kernel 2 [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] [6,5,3,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem support18 : Supported 5 tree18 := trivial
theorem check18 : guardTree 7 exceptions (lowerCut (lowerCut startLo 5 2) 14 1) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 7 1) tree18 = true :=
  by decide +kernel

def tree22 : Cover := (.fork 1 3 (.kernel 2 [2,2,2,2,2,2,2,2,1,1,1,1,1,1] [6,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 0 5 (.kernel 2 [4,4,2,2,2,2,2,2,1,1,1,1,1] [5,5,3,2,2,2,2,2,1,1,1,1,1,1,1,1]) (.four [3,2,2,2,1,1,1,1,1,1])))
theorem support22 : Supported 5 tree22 := ⟨trivial,⟨trivial,(fun | true=>bs5_0017 | false=>bs5_0018)⟩⟩
theorem check22 : guardTree 7 exceptions (lowerCut startLo 7 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 3 2) 9 1) 8 1) tree22 = true :=
  by decide +kernel

def tree23 : Cover := (.fork 1 3 (.kernel 2 [2,2,2,2,2,2,2,2,2,1,1,1,1] [6,3,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]) (.fork 0 5 (.fork 2 2 (.kernel 2 [4,4,2,2,2,2,2,2,2,1,1,1,1] [5,5,2,2,2,2,2,2,2,1,1,1,1,1,1]) (.four [2,2,2,2,2,1,1,1,1,1])) (.four [3,2,2,2,2,1,1,1,1])))
theorem support23 : Supported 5 tree23 := ⟨trivial,⟨⟨trivial,(fun | true=>bs5_0009 | false=>bs5_0010)⟩,(fun | true=>bs5_0019 | false=>bs5_0020)⟩⟩
theorem check23 : guardTree 7 exceptions (lowerCut (lowerCut startLo 7 2) 8 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 3 2) 9 1) tree23 = true :=
  by decide +kernel

def tree25 : Cover := (.fork 0 3 (.fork 11 1 (.kernel 2 [2,2,2,2,2,2,2,2,2,2,1,1,1,1] [3,3,3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1]) (.fork 12 1 (.kernel 2 [2,2,2,2,2,2,2,2,2,2,2,2,1] [3,3,3,2,2,2,2,2,2,2,2,2,1,1,1,1]) (.fork 0 2 (.kernel 2 [2,2,2,2,2,2,2,2,2,2,2,2,2,1] [2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]) (.kernel 2 [3,2,2,2,2,2,2,2,2,2,2,2,2] [3,3,2,2,2,2,2,2,2,2,2,2,2,1])))) (.kernel 3 [4,2,2,2,2,2,2,2,2,2,1,1] [4,4,3,2,2,2,2,2,2,2,2,2,2,1,1,1]))
theorem support25 : Supported 5 tree25 := ⟨⟨trivial,⟨trivial,⟨trivial,trivial⟩⟩⟩,trivial⟩
theorem check25 : guardTree 7 exceptions (lowerCut (lowerCut startLo 7 2) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 3 2) 0 4) tree25 = true :=
  by decide +kernel

def tree27 : Cover := (.fork 1 3 (.kernel 3 [5,2,2,2,2,2,2,2,2,2,1,1] [5,3,3,2,2,2,2,2,2,2,2,2,1,1,1]) (.fork 1 4 (.kernel 3 [5,4,2,2,2,2,2,2,2,2,1] [5,4,3,2,2,2,2,2,2,2,2,1,1]) (.fork 2 2 (.fork 10 1 (.kernel 0 [5,5,2,2,2,2,2,2,2,2,1,1] []) (.kernel 0 [5,5,2,2,2,2,2,2,2,2,2] [])) (.kernel 0 [5,5,3,2,2,2,2,2,2,2,1] []))))
theorem support27 : Supported 5 tree27 := ⟨trivial,⟨trivial,⟨⟨trivial,trivial⟩,trivial⟩⟩⟩
theorem check27 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 7 2) 9 2) 0 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 3 2) 0 5) tree27 = true :=
  by decide +kernel

def tree28 : Cover := (.fork 1 3 (.kernel 3 [6,2,2,2,2,2,2,2,2,2,1] [6,3,3,2,2,2,2,2,2,2,2,2,1,1]) (.fork 1 4 (.kernel 3 [6,4,2,2,2,2,2,2,2,2,1] [6,4,3,2,2,2,2,2,2,2,2,1]) (.fork 1 5 (.fork 2 2 (.kernel 0 [6,5,2,2,2,2,2,2,2,2,1] []) (.kernel 0 [6,5,3,2,2,2,2,2,2,2] [])) (.kernel 0 [6,6,2,2,2,2,2,2,2,2] []))))
theorem support28 : Supported 5 tree28 := ⟨trivial,⟨trivial,⟨⟨trivial,trivial⟩,trivial⟩⟩⟩
theorem check28 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 9 2) 0 5) 0 6) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 3 2) tree28 = true :=
  by decide +kernel

def tree31 : Cover := (.kernel 3 [3,3,3,3,2,2,2,2,1,1] [6,3,3,3,3,2,2,2,2,2,2,2,1,1,1,1])
theorem support31 : Supported 5 tree31 := trivial
theorem check31 : guardTree 7 exceptions (lowerCut (lowerCut startLo 7 2) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 5 2) 1 3) tree31 = true :=
  by decide +kernel

def tree34 : Cover := (.fork 0 4 (.kernel 3 [4,4,3,3,2,2,2,2,1,1,1] [4,4,3,3,2,2,2,2,2,2,2,1,1,1]) (.fork 1 4 (.kernel 3 [5,4,3,3,2,2,2,2,1,1,1] [5,4,3,3,2,2,2,2,2,2,1,1,1]) (.fork 8 1 (.four [4,2,2,2,1,1,1,1,1]) (.fork 9 1 (.four [5,2,2,2,2,1,1]) (.kernel 0 [5,5,3,3,2,2,2,2,2,2] [])))))
theorem support34 : Supported 5 tree34 := ⟨trivial,⟨trivial,⟨(fun | true=>bs5_0033 | false=>bs5_0034),⟨(fun | true=>bs5_0062 | false=>bs5_0063),trivial⟩⟩⟩⟩
theorem check34 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 7 2) 3 3) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 5 2) 4 2) 0 5) tree34 = true :=
  by decide +kernel

def tree35 : Cover := (.fork 1 4 (.kernel 3 [6,4,3,3,2,2,2,2,1,1] [6,4,3,3,2,2,2,2,2,2,1,1]) (.four [5,2,2,2,2,1,1]))
theorem support35 : Supported 5 tree35 := ⟨trivial,(fun | true=>bs5_0062 | false=>bs5_0063)⟩
theorem check35 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 3 3) 1 4) 0 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 5 2) 4 2) tree35 = true :=
  by decide +kernel

def tree36 : Cover := (.fork 8 1 (.four [4,2,2,2,1,1,1,1,1]) (.fork 10 0 (.fork 0 5 (.fork 1 4 (.kernel 3 [5,4,3,3,3,2,2,2,2,2] [5,4,3,3,3,2,2,2,2,2]) (.four [5,3,2,2,2,1])) (.four [6,2,2,2,2,1])) (.kernel 3 [4,4,3,3,3,2,2,2,2,1,1] [5,4,3,3,3,2,2,2,2,2,1,1])))
theorem support36 : Supported 5 tree36 := ⟨(fun | true=>bs5_0033 | false=>bs5_0034),⟨⟨⟨trivial,(fun | true=>bs5_0068 | false=>bs5_0069)⟩,(fun | true=>bs5_0111 | false=>bs5_0112)⟩,trivial⟩⟩
theorem check36 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 3 3) 1 4) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 5 2) tree36 = true :=
  by decide +kernel

def tree39 : Cover := (.fork 11 0 (.fork 7 2 (.kernel 3 [3,3,3,3,3,3,2,2,2,2,1] [3,3,3,3,3,3,3,2,2,2,2]) (.fork 8 2 (.kernel 3 [3,3,3,3,3,3,3,3,2,1] [3,3,3,3,3,3,3,3,2,2,1]) (.kernel 0 [3,3,3,3,3,3,3,3,3,1] []))) (.kernel 3 [3,3,3,3,3,3,2,2,1,1,1,1] [3,3,3,3,3,3,3,3,2,2,1,1,1,1]))
theorem support39 : Supported 5 tree39 := ⟨⟨trivial,⟨trivial,trivial⟩⟩,trivial⟩
theorem check39 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 7 2) 3 3) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 0 4) 0 3) tree39 = true :=
  by decide +kernel

def tree41 : Cover := (.fork 6 2 (.kernel 3 [4,3,3,3,3,3,2,2,1,1,1] [4,3,3,3,3,3,2,2,2,2,1,1,1]) (.fork 7 2 (.kernel 3 [4,3,3,3,3,3,3,2,1,1] [4,3,3,3,3,3,3,2,2,2,1,1]) (.fork 8 1 (.kernel 3 [4,3,3,3,3,3,3,3,1,1,1] [4,3,3,3,3,3,3,3,1,1,1]) (.fork 8 2 (.kernel 3 [4,3,3,3,3,3,3,3,2,1] [4,3,3,3,3,3,3,3,2,1]) (.kernel 0 [4,3,3,3,3,3,3,3,3] [])))))
theorem support41 : Supported 5 tree41 := ⟨trivial,⟨trivial,⟨trivial,⟨trivial,trivial⟩⟩⟩⟩
theorem check41 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 3 3) 5 3) 0 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 0 4) 1 3) tree41 = true :=
  by decide +kernel

def tree42 : Cover := (.fork 6 2 (.kernel 3 [4,4,3,3,3,3,2,2,1,1] [4,4,3,3,3,3,2,2,2,2,1,1]) (.fork 7 2 (.kernel 3 [4,4,3,3,3,3,3,2,1,1] [4,4,3,3,3,3,3,2,2,1,1]) (.fork 8 1 (.four [4,3,3,3,1,1]) (.four [4,3,3,3,2]))))
theorem support42 : Supported 5 tree42 := ⟨trivial,⟨trivial,⟨(fun | true=>bs5_0043 | false=>bs5_0044),(fun | true=>bs5_0045 | false=>bs5_0046)⟩⟩⟩
theorem check42 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 3 3) 5 3) 0 4) 1 4) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 0 4) tree42 = true :=
  by decide +kernel

def tree43 : Cover := (.fork 9 0 (.four [4,3,3,3,2]) (.fork 1 3 (.kernel 3 [5,3,3,3,3,3,2,2,1,1] [6,3,3,3,3,3,3,3,2,2,1,1]) (.fork 0 5 (.fork 1 4 (.kernel 3 [5,4,3,3,3,3,2,2,1,1] [5,4,3,3,3,3,3,2,2,1,1]) (.four [5,4,2,2,1,1])) (.kernel 3 [6,4,3,3,3,3,2,2,1,1] [6,4,3,3,3,3,2,2,1,1]))))
theorem support43 : Supported 5 tree43 := ⟨(fun | true=>bs5_0045 | false=>bs5_0046),⟨trivial,⟨⟨trivial,(fun | true=>bs5_0079 | false=>bs5_0080)⟩,trivial⟩⟩⟩
theorem check43 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 3 3) 5 3) 0 5) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) tree43 = true :=
  by decide +kernel

def tree48 : Cover := (.fork 1 7 (.four [7,2,2,2,2]) (.four [8,2,2,2,1]))
theorem support48 : Supported 5 tree48 := ⟨(fun | true=>bs5_0156 | false=>bs5_0157),(fun | true=>bs5_0182 | false=>bs5_0183)⟩
theorem check48 : guardTree 7 exceptions (lowerCut startLo 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 9 0) 4 2) 3 2) tree48 = true :=
  by decide +kernel

def tree49 : Cover := (.fork 8 0 (.four [7,4,2,2]) (.fork 0 8 (.four [7,2,2,2,2]) (.fork 1 5 (.four [7,2,2,2,2]) (.four [9,3,1,1,1]))))
theorem support49 : Supported 5 tree49 := ⟨(fun | true=>bs5_0169 | false=>bs5_0170),⟨(fun | true=>bs5_0156 | false=>bs5_0157),⟨(fun | true=>bs5_0156 | false=>bs5_0157),(fun | true=>extra1 | false=>bs5_0200)⟩⟩⟩
theorem check49 : guardTree 7 exceptions (lowerCut (lowerCut startLo 0 7) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 9 0) 4 2) tree49 = true :=
  by decide +kernel

def tree50 : Cover := (.four [4,3,3,3,2])
theorem support50 : Supported 5 tree50 := (fun | true=>bs5_0045 | false=>bs5_0046)
theorem check50 : guardTree 7 exceptions (lowerCut (lowerCut startLo 0 7) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 9 0) tree50 = true :=
  by decide +kernel

def tree55 : Cover := (.fork 8 1 (.four [7,2,2,2,1,1]) (.fork 0 7 (.fork 1 5 (.one [5,2,2,2,2,2,2,2,2]) (.four [6,2,2,2,2,1])) (.one [5,2,2,2,2,2,2,2,2])))
theorem support55 : Supported 5 tree55 := ⟨(fun | true=>bs5_0154 | false=>bs5_0155),⟨⟨(fun | true=>bs6_0168 | false=>bs6_0169),(fun | true=>bs5_0111 | false=>bs5_0112)⟩,(fun | true=>bs6_0168 | false=>bs6_0169)⟩⟩
theorem check55 : guardTree 7 exceptions (lowerCut (lowerCut startLo 0 7) 9 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 10 0) 3 2) 2 2) 0 8) tree55 = true :=
  by decide +kernel

def tree56 : Cover := (.fork 1 5 (.fork 1 3 (.one [5,2,2,2,2,2,2,2,2]) (.four [6,2,2,2,2,1])) (.four [8,2,2,1,1,1]))
theorem support56 : Supported 5 tree56 := ⟨⟨(fun | true=>bs6_0168 | false=>bs6_0169),(fun | true=>bs5_0111 | false=>bs5_0112)⟩,(fun | true=>bs5_0180 | false=>bs5_0181)⟩
theorem check56 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 7) 9 1) 0 9) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 10 0) 3 2) 2 2) tree56 = true :=
  by decide +kernel

def tree58 : Cover := (.fork 0 8 (.fork 0 7 (.fork 1 4 (.one [4,3,2,2,2,2,2,2,2]) (.four [6,2,2,2,2,1])) (.fork 1 3 (.one [4,3,2,2,2,2,2,2,2]) (.four [6,2,2,2,2,1]))) (.four [6,2,2,2,2,1]))
theorem support58 : Supported 5 tree58 := ⟨⟨⟨(fun | true=>bs6_0104 | false=>bs6_0105),(fun | true=>bs5_0111 | false=>bs5_0112)⟩,⟨(fun | true=>bs6_0104 | false=>bs6_0105),(fun | true=>bs5_0111 | false=>bs5_0112)⟩⟩,(fun | true=>bs5_0111 | false=>bs5_0112)⟩
theorem check58 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 7) 9 1) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 10 0) 3 2) 1 5) tree58 = true :=
  by decide +kernel

def tree59 : Cover := (.fork 0 8 (.four [7,2,2,2,1,1]) (.four [9,2,1,1,1,1]))
theorem support59 : Supported 5 tree59 := ⟨(fun | true=>bs5_0154 | false=>bs5_0155),(fun | true=>bs5_0195 | false=>bs5_0196)⟩
theorem check59 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 9 1) 2 3) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 10 0) 3 2) tree59 = true :=
  by decide +kernel

def tree61 : Cover := (.fork 7 1 (.four [6,3,3,1,1,1]) (.fork 0 7 (.fork 1 3 (.fork 4 2 (.one [3,3,3,2,2,2,2,2,2]) (.four [5,3,2,2,2,1])) (.four [6,2,2,2,2,1])) (.four [6,2,2,2,2,1])))
theorem support61 : Supported 5 tree61 := ⟨(fun | true=>bs5_0121 | false=>bs5_0122),⟨⟨⟨(fun | true=>bs6_0060 | false=>bs6_0061),(fun | true=>bs5_0068 | false=>bs5_0069)⟩,(fun | true=>bs5_0111 | false=>bs5_0112)⟩,(fun | true=>bs5_0111 | false=>bs5_0112)⟩⟩
theorem check61 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 7) 9 1) 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 10 0) 1 4) tree61 = true :=
  by decide +kernel

def tree62 : Cover := (.four [6,3,2,2,1,1])
theorem support62 : Supported 5 tree62 := (fun | true=>bs5_0117 | false=>bs5_0118)
theorem check62 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 9 1) 3 3) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 10 0) tree62 = true :=
  by decide +kernel

def tree64 : Cover := (.four [7,3,1,1,1,1,1])
theorem support64 : Supported 5 tree64 := (fun | true=>bs5_0158 | false=>bs5_0159)
theorem check64 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 7) 9 1) 10 1) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 6 1) tree64 = true :=
  by decide +kernel

def tree68 : Cover := (.fork 3 2 (.fork 2 2 (.one [3,2,2,2,2,2,2,2,2,2]) (.one [3,3,2,2,2,2,2,2,2,1])) (.four [4,3,2,2,2,1,1]))
theorem support68 : Supported 5 tree68 := ⟨⟨(fun | true=>bs6_0036 | false=>bs6_0037),(fun | true=>bs6_0050 | false=>bs6_0051)⟩,(fun | true=>bs5_0039 | false=>bs5_0040)⟩
theorem check68 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 9 1) 10 1) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 0 7) 1 4) 1 3) tree68 = true :=
  by decide +kernel

end
end KiwiLean.S0047.BaseCert.Seven
