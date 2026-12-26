import KiwiLean.S0047.BaseSigned5_000
import KiwiLean.S0047.BaseSigned5_001
import KiwiLean.S0047.BaseSigned5_002
import KiwiLean.S0047.BaseSigned5_003
import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.BaseSigned5_005
import KiwiLean.S0047.BaseSigned5_006
import KiwiLean.S0047.BaseSigned6_000
import KiwiLean.S0047.BaseSigned6_001
import KiwiLean.S0047.BaseSigned6_002
import KiwiLean.S0047.FiniteCyclicSevenSeeds

namespace KiwiLean.S0047.BaseCert.Seven
noncomputable section
open OAI.Saxl Cut
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def tree69 : Cover := (.fork 3 2 (.fork 2 2 (.one [4,2,2,2,2,2,2,2,2,1]) (.four [5,2,2,2,2,1,1])) (.four [6,2,2,2,1,1,1]))
theorem support69 : Supported 5 tree69 := ⟨⟨(fun | true=>bs6_0090 | false=>bs6_0091),(fun | true=>bs5_0062 | false=>bs5_0063)⟩,(fun | true=>bs5_0109 | false=>bs5_0110)⟩
theorem check69 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 9 1) 10 1) 6 2) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 0 7) 1 4) tree69 = true :=
  by decide +kernel

def tree70 : Cover := (.four [5,2,2,2,2,1,1])
theorem support70 : Supported 5 tree70 := (fun | true=>bs5_0062 | false=>bs5_0063)
theorem check70 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 9 1) 10 1) 6 2) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 0 7) tree70 = true :=
  by decide +kernel

def tree71 : Cover := (.fork 1 3 (.fork 0 8 (.fork 2 2 (.one [3,2,2,2,2,2,2,2,2,2]) (.four [5,2,2,2,2,1,1])) (.fork 2 2 (.one [4,2,2,2,2,2,2,2,2,1]) (.four [6,2,2,2,1,1,1]))) (.four [5,2,2,2,2,1,1]))
theorem support71 : Supported 5 tree71 := ⟨⟨⟨(fun | true=>bs6_0036 | false=>bs6_0037),(fun | true=>bs5_0062 | false=>bs5_0063)⟩,⟨(fun | true=>bs6_0090 | false=>bs6_0091),(fun | true=>bs5_0109 | false=>bs5_0110)⟩⟩,(fun | true=>bs5_0062 | false=>bs5_0063)⟩
theorem check71 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 9 1) 10 1) 6 2) 0 8) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) tree71 = true :=
  by decide +kernel

def tree74 : Cover := (.four [4,2,1,1,1,1,1,1,1,1,1])
theorem support74 : Supported 5 tree74 := (fun | true=>bs5_0029 | false=>bs5_0030)
theorem check74 : guardTree 7 exceptions (lowerCut (lowerCut startLo 0 7) 11 1) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 4 1) 15 0) tree74 = true :=
  by decide +kernel

def tree77 : Cover := (.four [3,1,1,1,1,1,1,1,1,1,1,1,1])
theorem support77 : Supported 5 tree77 := (fun | true=>bs5_0011 | false=>bs5_0012)
theorem check77 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 4 1) 0 7) 17 0) tree77 = true :=
  by decide +kernel

def tree79 : Cover := (.fork 1 2 (.fork 1 1 .critical (.one [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.fork 1 3 (.one [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 1 4 (.one [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1]))))
theorem support79 : Supported 5 tree79 := ⟨⟨trivial,(fun | true=>bs6_0000 | false=>bs6_0001)⟩,⟨(fun | true=>bs6_0018 | false=>bs6_0019),⟨(fun | true=>bs6_0074 | false=>bs6_0075),(fun | true=>bs5_0001 | false=>bs5_0002)⟩⟩⟩
theorem check79 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 15 1) 17 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 4 1) 0 7) 2 1) tree79 = true :=
  by decide +kernel

def tree80 : Cover := (.fork 18 0 (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 1 2 (.fork 3 1 (.one [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.one [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.one [3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])))
theorem support80 : Supported 5 tree80 := ⟨(fun | true=>bs5_0001 | false=>bs5_0002),⟨⟨(fun | true=>bs6_0002 | false=>bs6_0003),(fun | true=>bs6_0004 | false=>bs6_0005)⟩,(fun | true=>bs6_0020 | false=>bs6_0021)⟩⟩
theorem check80 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 15 1) 17 1) 2 2) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 4 1) 0 7) tree80 = true :=
  by decide +kernel

def tree83 : Cover := (.fork 1 2 (.fork 2 1 (.one [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.one [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.fork 2 2 (.fork 2 1 (.one [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [3,1,1,1,1,1,1,1,1,1,1,1,1])))
theorem support83 : Supported 5 tree83 := ⟨⟨(fun | true=>bs6_0000 | false=>bs6_0001),(fun | true=>bs6_0004 | false=>bs6_0005)⟩,⟨⟨(fun | true=>bs6_0074 | false=>bs6_0075),(fun | true=>bs5_0001 | false=>bs5_0002)⟩,(fun | true=>bs5_0011 | false=>bs5_0012)⟩⟩
theorem check83 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 15 1) 0 8) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 4 1) 0 8) 1 3) tree83 = true :=
  by decide +kernel

def tree84 : Cover := (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem support84 : Supported 5 tree84 := (fun | true=>bs5_0001 | false=>bs5_0002)
theorem check84 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 15 1) 0 8) 1 4) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 4 1) 0 8) tree84 = true :=
  by decide +kernel

def tree85 : Cover := (.fork 2 1 (.fork 1 2 (.one [3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem support85 : Supported 5 tree85 := ⟨⟨(fun | true=>bs6_0018 | false=>bs6_0019),(fun | true=>bs5_0001 | false=>bs5_0002)⟩,(fun | true=>bs5_0001 | false=>bs5_0002)⟩
theorem check85 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 15 1) 0 8) 0 9) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 4 1) tree85 = true :=
  by decide +kernel

def tree88 : Cover := (.fork 5 1 (.fork 2 2 (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,1,1,1,1,1,1,1,1,1,1,1])) (.fork 0 7 (.fork 3 2 (.four [2,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,3,1,1,1,1,1,1,1,1])) (.four [3,2,1,1,1,1,1,1,1,1,1,1])))
theorem support88 : Supported 5 tree88 := ⟨⟨(fun | true=>bs5_0001 | false=>bs5_0002),(fun | true=>bs5_0027 | false=>bs5_0028)⟩,⟨⟨(fun | true=>bs5_0003 | false=>bs5_0004),(fun | true=>bs5_0035 | false=>bs5_0036)⟩,(fun | true=>bs5_0013 | false=>bs5_0014)⟩⟩
theorem check88 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 4 2) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 1 3) 6 1) tree88 = true :=
  by decide +kernel

def tree92 : Cover := (.fork 8 1 (.fork 7 1 (.four [2,2,2,1,1,1,1,1,1,1,1,1]) (.four [2,2,2,2,1,1,1,1,1,1,1])) (.fork 9 1 (.four [2,2,2,2,2,1,1,1,1,1]) (.fork 10 1 (.one [2,2,2,2,2,2,2,2,2,1,1,1]) (.kernel 0 [7,2,2,2,2,2,2,2,2,2,2,1] []))))
theorem support92 : Supported 5 tree92 := ⟨⟨(fun | true=>bs5_0005 | false=>bs5_0006),(fun | true=>bs5_0007 | false=>bs5_0008)⟩,⟨(fun | true=>bs5_0009 | false=>bs5_0010),⟨(fun | true=>bs6_0016 | false=>bs6_0017),trivial⟩⟩⟩
theorem check92 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 4 2) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 1 3) 0 7) 2 2) 1 2) tree92 = true :=
  by decide +kernel

def tree93 : Cover := (.fork 8 1 (.four [2,2,2,2,1,1,1,1,1,1,1]) (.fork 9 1 (.four [3,2,2,2,2,1,1,1,1]) (.one [3,2,2,2,2,2,2,2,2,1,1])))
theorem support93 : Supported 5 tree93 := ⟨(fun | true=>bs5_0007 | false=>bs5_0008),⟨(fun | true=>bs5_0019 | false=>bs5_0020),(fun | true=>bs6_0034 | false=>bs6_0035)⟩⟩
theorem check93 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 4 2) 6 2) 1 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 1 3) 0 7) 2 2) tree93 = true :=
  by decide +kernel

def tree94 : Cover := (.fork 3 2 (.four [2,2,2,2,2,1,1,1,1,1]) (.four [4,2,2,2,1,1,1,1,1]))
theorem support94 : Supported 5 tree94 := ⟨(fun | true=>bs5_0009 | false=>bs5_0010),(fun | true=>bs5_0033 | false=>bs5_0034)⟩
theorem check94 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 4 2) 6 2) 2 3) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 1 3) 0 7) tree94 = true :=
  by decide +kernel

def tree95 : Cover := (.fork 1 2 (.fork 0 8 (.fork 8 1 (.four [2,2,2,2,1,1,1,1,1,1,1]) (.one [2,2,2,2,2,2,2,2,2,1,1,1])) (.four [2,2,2,2,2,1,1,1,1,1])) (.four [2,2,2,2,2,1,1,1,1,1]))
theorem support95 : Supported 5 tree95 := ⟨⟨⟨(fun | true=>bs5_0007 | false=>bs5_0008),(fun | true=>bs6_0016 | false=>bs6_0017)⟩,(fun | true=>bs5_0009 | false=>bs5_0010)⟩,(fun | true=>bs5_0009 | false=>bs5_0010)⟩
theorem check95 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 4 2) 6 2) 0 8) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 1 3) tree95 = true :=
  by decide +kernel

def tree97 : Cover := (.fork 1 4 (.fork 6 1 (.four [3,2,1,1,1,1,1,1,1,1,1,1]) (.four [2,2,2,2,2,1,1,1,1,1])) (.fork 1 5 (.fork 2 2 (.four [2,2,2,2,1,1,1,1,1,1,1]) (.four [4,2,2,1,1,1,1,1,1,1])) (.four [4,2,2,1,1,1,1,1,1,1])))
theorem support97 : Supported 5 tree97 := ⟨⟨(fun | true=>bs5_0013 | false=>bs5_0014),(fun | true=>bs5_0009 | false=>bs5_0010)⟩,⟨⟨(fun | true=>bs5_0007 | false=>bs5_0008),(fun | true=>bs5_0031 | false=>bs5_0032)⟩,(fun | true=>bs5_0031 | false=>bs5_0032)⟩⟩
theorem check97 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 4 2) 1 4) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 7) tree97 = true :=
  by decide +kernel

def tree98 : Cover := (.fork 1 4 (.fork 2 2 (.four [2,2,2,2,1,1,1,1,1,1,1]) (.four [4,2,2,1,1,1,1,1,1,1])) (.four [4,2,2,1,1,1,1,1,1,1]))
theorem support98 : Supported 5 tree98 := ⟨⟨(fun | true=>bs5_0007 | false=>bs5_0008),(fun | true=>bs5_0031 | false=>bs5_0032)⟩,(fun | true=>bs5_0031 | false=>bs5_0032)⟩
theorem check98 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 4 2) 1 4) 0 8) (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) tree98 = true :=
  by decide +kernel

def tree102 : Cover := (.fork 3 2 (.fork 0 11 (.four [10,3,2]) (.fork 1 9 (.four [11,2,2]) (.four [12,2,1]))) (.four [9,3,3]))
theorem support102 : Supported 5 tree102 := ⟨⟨(fun | true=>extra2 | false=>extra3),⟨(fun | true=>extra4 | false=>bs5_0213),(fun | true=>extra5 | false=>bs5_0216)⟩⟩,(fun | true=>extra6 | false=>bs5_0201)⟩
theorem check102 : guardTree 7 exceptions (lowerCut startLo 0 10) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 7 0) 0 14) 0 12) tree102 = true :=
  by decide +kernel

def tree103 : Cover := (.fork 0 13 (.fork 1 7 (.four [10,3,2]) (.four [13,1,1])) (.fork 1 6 (.four [11,2,2]) (.four [13,1,1])))
theorem support103 : Supported 5 tree103 := ⟨⟨(fun | true=>extra2 | false=>extra3),(fun | true=>extra7 | false=>bs5_0217)⟩,⟨(fun | true=>extra4 | false=>bs5_0213),(fun | true=>extra7 | false=>bs5_0217)⟩⟩
theorem check103 : guardTree 7 exceptions (lowerCut (lowerCut startLo 0 10) 0 13) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 7 0) 0 14) tree103 = true :=
  by decide +kernel

def tree104 : Cover := (.fork 1 4 (.fork 0 18 (.four [11,2,2]) (.four [13,1,1])) (.four [12,2,1]))
theorem support104 : Supported 5 tree104 := ⟨⟨(fun | true=>extra4 | false=>bs5_0213),(fun | true=>extra7 | false=>bs5_0217)⟩,(fun | true=>extra5 | false=>bs5_0216)⟩
theorem check104 : guardTree 7 exceptions (lowerCut (lowerCut startLo 0 10) 0 15) (upperCut (upperCut (fun _ => tri 7) 2 3) 7 0) tree104 = true :=
  by decide +kernel

def tree109 : Cover := (.fork 1 3 (.fork 7 1 (.four [6,3,2,1,1,1,1]) (.fork 2 2 (.fork 1 2 (.one [4,2,2,2,2,2,2,2,2,1]) (.four [5,2,2,2,2,1,1])) (.four [6,2,2,2,2,1]))) (.four [4,3,2,2,2,1,1]))
theorem support109 : Supported 5 tree109 := ⟨⟨(fun | true=>bs5_0115 | false=>bs5_0116),⟨⟨(fun | true=>bs6_0090 | false=>bs6_0091),(fun | true=>bs5_0062 | false=>bs5_0063)⟩,(fun | true=>bs5_0111 | false=>bs5_0112)⟩⟩,(fun | true=>bs5_0039 | false=>bs5_0040)⟩
theorem check109 : guardTree 7 exceptions (lowerCut (lowerCut startLo 0 10) 7 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 11) 1 4) 0 10) 11 0) tree109 = true :=
  by decide +kernel

def tree110 : Cover := (.fork 4 1 (.fork 3 1 (.fork 2 1 (.fork 1 2 (.one [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [3,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [3,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [4,1,1,1,1,1,1,1,1,1,1,1])) (.four [2,2,2,2,1,1,1,1,1,1,1]))
theorem support110 : Supported 5 tree110 := ⟨⟨⟨⟨(fun | true=>bs6_0074 | false=>bs6_0075),(fun | true=>bs5_0011 | false=>bs5_0012)⟩,(fun | true=>bs5_0011 | false=>bs5_0012)⟩,(fun | true=>bs5_0027 | false=>bs5_0028)⟩,(fun | true=>bs5_0007 | false=>bs5_0008)⟩
theorem check110 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 11 1) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 11) 1 4) 0 10) tree110 = true :=
  by decide +kernel

def tree112 : Cover := (.fork 2 2 (.fork 3 1 (.four [2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,2,1,1,1,1,1,1,1,1,1])) (.fork 1 3 (.four [6,1,1,1,1,1,1,1,1,1]) (.four [7,1,1,1,1,1,1,1,1])))
theorem support112 : Supported 5 tree112 := ⟨⟨(fun | true=>bs5_0001 | false=>bs5_0002),(fun | true=>bs5_0029 | false=>bs5_0030)⟩,⟨(fun | true=>bs5_0103 | false=>bs5_0104),(fun | true=>bs5_0148 | false=>bs5_0149)⟩⟩
theorem check112 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 0 11) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 11) 1 4) 5 1) tree112 = true :=
  by decide +kernel

def tree113 : Cover := (.fork 9 0 (.four [6,3,2,2,2]) (.four [3,2,2,2,2,1,1,1,1]))
theorem support113 : Supported 5 tree113 := ⟨(fun | true=>bs5_0119 | false=>bs5_0120),(fun | true=>bs5_0019 | false=>bs5_0020)⟩
theorem check113 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 0 11) 5 2) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 11) 1 4) tree113 = true :=
  by decide +kernel

def tree116 : Cover := (.fork 10 0 (.fork 1 7 (.four [7,2,2,2,1,1]) (.four [9,2,1,1,1,1])) (.four [4,2,1,1,1,1,1,1,1,1,1]))
theorem support116 : Supported 5 tree116 := ⟨⟨(fun | true=>bs5_0154 | false=>bs5_0155),(fun | true=>bs5_0195 | false=>bs5_0196)⟩,(fun | true=>bs5_0029 | false=>bs5_0030)⟩
theorem check116 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 1 5) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 11) 2 2) 0 10) tree116 = true :=
  by decide +kernel

def tree117 : Cover := (.fork 1 6 (.fork 1 5 (.fork 4 1 (.four [6,1,1,1,1,1,1,1,1,1]) (.four [6,2,2,2,1,1,1])) (.fork 4 1 (.four [7,1,1,1,1,1,1,1,1]) (.four [8,2,2,1,1,1]))) (.four [7,2,1,1,1,1,1,1]))
theorem support117 : Supported 5 tree117 := ⟨⟨⟨(fun | true=>bs5_0103 | false=>bs5_0104),(fun | true=>bs5_0109 | false=>bs5_0110)⟩,⟨(fun | true=>bs5_0148 | false=>bs5_0149),(fun | true=>bs5_0180 | false=>bs5_0181)⟩⟩,(fun | true=>bs5_0150 | false=>bs5_0151)⟩
theorem check117 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 1 5) 0 11) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 11) 2 2) tree117 = true :=
  by decide +kernel

def tree118 : Cover := (.fork 4 1 (.fork 0 10 (.fork 1 6 (.four [7,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1])) (.four [8,1,1,1,1,1,1,1])) (.four [6,2,2,2,1,1,1]))
theorem support118 : Supported 5 tree118 := ⟨⟨⟨(fun | true=>bs5_0148 | false=>bs5_0149),(fun | true=>bs5_0193 | false=>bs5_0194)⟩,(fun | true=>bs5_0176 | false=>bs5_0177)⟩,(fun | true=>bs5_0109 | false=>bs5_0110)⟩
theorem check118 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 1 5) 2 3) (upperCut (upperCut (fun _ => tri 7) 2 3) 0 11) tree118 = true :=
  by decide +kernel

def tree122 : Cover := (.fork 0 15 (.fork 0 13 (.four [3,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [4,1,1,1,1,1,1,1,1,1,1,1])) (.fork 0 17 (.four [7,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1])))
theorem support122 : Supported 5 tree122 := ⟨⟨(fun | true=>bs5_0011 | false=>bs5_0012),(fun | true=>bs5_0027 | false=>bs5_0028)⟩,⟨(fun | true=>bs5_0148 | false=>bs5_0149),(fun | true=>bs5_0193 | false=>bs5_0194)⟩⟩
theorem check122 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 1 3) 1 2) 3 1) tree122 = true :=
  by decide +kernel

def tree123 : Cover := (.fork 5 1 (.fork 0 14 (.four [6,1,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1])) (.fork 0 13 (.four [3,2,2,2,2,1,1,1,1]) (.four [7,2,2,2,1,1])))
theorem support123 : Supported 5 tree123 := ⟨⟨(fun | true=>bs5_0103 | false=>bs5_0104),(fun | true=>bs5_0193 | false=>bs5_0194)⟩,⟨(fun | true=>bs5_0019 | false=>bs5_0020),(fun | true=>bs5_0154 | false=>bs5_0155)⟩⟩
theorem check123 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 0 12) 3 2) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 1 3) 1 2) tree123 = true :=
  by decide +kernel

def tree126 : Cover := (.fork 5 1 (.fork 2 2 (.four [4,2,1,1,1,1,1,1,1,1,1]) (.four [7,1,1,1,1,1,1,1,1])) (.four [6,2,2,2,1,1,1]))
theorem support126 : Supported 5 tree126 := ⟨⟨(fun | true=>bs5_0029 | false=>bs5_0030),(fun | true=>bs5_0148 | false=>bs5_0149)⟩,(fun | true=>bs5_0109 | false=>bs5_0110)⟩
theorem check126 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 0 12) 1 3) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 1 3) 0 13) 0 12) tree126 = true :=
  by decide +kernel

def tree127 : Cover := (.fork 2 2 (.fork 4 1 (.four [6,1,1,1,1,1,1,1,1,1]) (.four [6,2,2,2,1,1,1])) (.four [6,2,2,1,1,1,1,1]))
theorem support127 : Supported 5 tree127 := ⟨⟨(fun | true=>bs5_0103 | false=>bs5_0104),(fun | true=>bs5_0109 | false=>bs5_0110)⟩,(fun | true=>bs5_0107 | false=>bs5_0108)⟩
theorem check127 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 0 12) 1 3) 0 13) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 1 3) 0 13) tree127 = true :=
  by decide +kernel

def tree128 : Cover := (.fork 3 1 (.fork 0 15 (.four [7,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1])) (.four [7,2,2,1,1,1,1]))
theorem support128 : Supported 5 tree128 := ⟨⟨(fun | true=>bs5_0148 | false=>bs5_0149),(fun | true=>bs5_0193 | false=>bs5_0194)⟩,(fun | true=>bs5_0152 | false=>bs5_0153)⟩
theorem check128 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 0 12) 1 3) 0 14) (upperCut (upperCut (fun _ => tri 7) 2 3) 1 3) tree128 = true :=
  by decide +kernel

end
end KiwiLean.S0047.BaseCert.Seven
