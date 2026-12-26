import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.BaseSigned5_000
import KiwiLean.S0047.FiniteCyclicSixSeeds

namespace KiwiLean.S0047.BaseCert.Six
noncomputable section
open OAI.Saxl Cut
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def tree69 : Cover := (.fork 1 1 .critical (.fork 2 1 (.one [2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.one [2,2,1,1,1,1,1,1,1,1,1,1,1])))
theorem support69 : Supported 4 tree69 := ⟨trivial,⟨(fun | true=>bs5_0001 | false=>bs5_0002),(fun | true=>bs5_0003 | false=>bs5_0004)⟩⟩
theorem check69 : guardTree 6 exceptions (lowerCut (lowerCut startLo 7 1) 0 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 3 1) 1 3) 0 8) 1 2) 0 6) tree69 = true :=
  by decide +kernel

def tree70 : Cover := (.fork 0 7 (.fork 1 1 (.one [2,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.one [2,2,1,1,1,1,1,1,1,1,1,1,1])) (.fork 1 1 (.one [3,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,1,1,1,1,1,1,1,1])))
theorem support70 : Supported 4 tree70 := ⟨⟨(fun | true=>bs5_0001 | false=>bs5_0002),(fun | true=>bs5_0003 | false=>bs5_0004)⟩,⟨(fun | true=>bs5_0011 | false=>bs5_0012),(fun | true=>bs4_0001 | false=>bs4_0002)⟩⟩
theorem check70 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 0 7) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 3 1) 1 3) 0 8) 1 2) tree70 = true :=
  by decide +kernel

def tree71 : Cover := (.fork 0 6 (.fork 2 1 (.one [3,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,1,1,1,1,1,1,1,1])) (.four [2,1,1,1,1,1,1,1,1]))
theorem support71 : Supported 4 tree71 := ⟨⟨(fun | true=>bs5_0011 | false=>bs5_0012),(fun | true=>bs4_0001 | false=>bs4_0002)⟩,(fun | true=>bs4_0001 | false=>bs4_0002)⟩
theorem check71 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 1 3) (upperCut (upperCut (upperCut (fun _ => tri 6) 3 1) 1 3) 0 8) tree71 = true :=
  by decide +kernel

def tree72 : Cover := (.fork 0 10 (.fork 0 9 (.four [2,1,1,1,1,1,1,1,1]) (.four [3,1,1,1,1,1,1,1])) (.four [3,1,1,1,1,1,1,1]))
theorem support72 : Supported 4 tree72 := ⟨⟨(fun | true=>bs4_0001 | false=>bs4_0002),(fun | true=>bs4_0005 | false=>bs4_0006)⟩,(fun | true=>bs4_0005 | false=>bs4_0006)⟩
theorem check72 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 0 9) (upperCut (upperCut (fun _ => tri 6) 3 1) 1 3) tree72 = true :=
  by decide +kernel

def tree73 : Cover := (.fork 0 7 (.fork 0 6 (.fork 2 2 (.four [2,1,1,1,1,1,1,1,1]) (.four [3,2,1,1,1,1,1])) (.four [3,1,1,1,1,1,1,1])) (.four [3,2,1,1,1,1,1]))
theorem support73 : Supported 4 tree73 := ⟨⟨⟨(fun | true=>bs4_0001 | false=>bs4_0002),(fun | true=>bs4_0007 | false=>bs4_0008)⟩,(fun | true=>bs4_0005 | false=>bs4_0006)⟩,(fun | true=>bs4_0007 | false=>bs4_0008)⟩
theorem check73 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 1 4) (upperCut (fun _ => tri 6) 3 1) tree73 = true :=
  by decide +kernel

def tree78 : Cover := (.fork 5 1 (.four [2,1,1,1,1,1,1,1,1]) (.fork 6 1 (.four [3,2,1,1,1,1,1]) (.fork 7 1 (.kernel 0 [6,2,2,2,2,2,2,1,1,1] []) (.kernel 0 [6,2,2,2,2,2,2,2,1] []))))
theorem support78 : Supported 4 tree78 := ⟨(fun | true=>bs4_0001 | false=>bs4_0002),⟨(fun | true=>bs4_0007 | false=>bs4_0008),⟨trivial,trivial⟩⟩⟩
theorem check78 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 0 6) 2 2) 1 3) 1 2) tree78 = true :=
  by decide +kernel

def tree79 : Cover := (.fork 5 1 (.four [3,1,1,1,1,1,1,1]) (.fork 6 1 (.four [3,2,1,1,1,1,1]) (.fork 7 1 (.kernel 0 [6,3,2,2,2,2,2,1,1] []) (.kernel 0 [6,3,2,2,2,2,2,2] []))))
theorem support79 : Supported 4 tree79 := ⟨(fun | true=>bs4_0005 | false=>bs4_0006),⟨(fun | true=>bs4_0007 | false=>bs4_0008),⟨trivial,trivial⟩⟩⟩
theorem check79 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) 1 3) (upperCut (upperCut (upperCut (fun _ => tri 6) 0 6) 2 2) 1 3) tree79 = true :=
  by decide +kernel

def tree80 : Cover := (.fork 1 4 (.fork 5 1 (.four [3,2,1,1,1,1,1]) (.fork 6 1 (.four [3,2,1,1,1,1,1]) (.kernel 0 [6,4,2,2,2,2,2,1] []))) (.four [3,2,1,1,1,1,1]))
theorem support80 : Supported 4 tree80 := ⟨⟨(fun | true=>bs4_0007 | false=>bs4_0008),⟨(fun | true=>bs4_0007 | false=>bs4_0008),trivial⟩⟩,(fun | true=>bs4_0007 | false=>bs4_0008)⟩
theorem check80 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) 1 4) (upperCut (upperCut (fun _ => tri 6) 0 6) 2 2) tree80 = true :=
  by decide +kernel

def tree82 : Cover := (.four [3,2,1,1,1,1,1])
theorem support82 : Supported 4 tree82 := (fun | true=>bs4_0007 | false=>bs4_0008)
theorem check82 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) 2 3) (upperCut (upperCut (fun _ => tri 6) 0 6) 4 1) tree82 = true :=
  by decide +kernel

def tree83 : Cover := (.fork 1 3 (.fork 3 2 (.fork 5 1 (.four [3,2,1,1,1,1,1]) (.fork 6 1 (.four [3,2,1,1,1,1,1]) (.kernel 0 [6,3,3,2,2,2,2,1] []))) (.four [3,2,1,1,1,1,1])) (.four [3,2,1,1,1,1,1]))
theorem support83 : Supported 4 tree83 := ⟨⟨⟨(fun | true=>bs4_0007 | false=>bs4_0008),⟨(fun | true=>bs4_0007 | false=>bs4_0008),trivial⟩⟩,(fun | true=>bs4_0007 | false=>bs4_0008)⟩,(fun | true=>bs4_0007 | false=>bs4_0008)⟩
theorem check83 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) 2 3) 4 2) (upperCut (fun _ => tri 6) 0 6) tree83 = true :=
  by decide +kernel

def tree87 : Cover := (.four [3,1,1,1,1,1,1,1])
theorem support87 : Supported 4 tree87 := (fun | true=>bs4_0005 | false=>bs4_0006)
theorem check87 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) 0 7) (upperCut (upperCut (upperCut (fun _ => tri 6) 0 7) 1 3) 5 1) tree87 = true :=
  by decide +kernel

def tree89 : Cover := (.fork 6 1 (.four [3,2,1,1,1,1,1]) (.fork 7 1 (.kernel 0 [7,2,2,2,2,2,2,1,1] []) (.kernel 0 [7,2,2,2,2,2,2,2] [])))
theorem support89 : Supported 4 tree89 := ⟨(fun | true=>bs4_0007 | false=>bs4_0008),⟨trivial,trivial⟩⟩
theorem check89 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) 0 7) 5 2) (upperCut (upperCut (upperCut (fun _ => tri 6) 0 7) 1 3) 1 2) tree89 = true :=
  by decide +kernel

def tree90 : Cover := (.fork 2 2 (.fork 6 1 (.four [3,2,1,1,1,1,1]) (.kernel 0 [7,3,2,2,2,2,2,1] [])) (.four [6,2,1,1]))
theorem support90 : Supported 4 tree90 := ⟨⟨(fun | true=>bs4_0007 | false=>bs4_0008),trivial⟩,(fun | true=>bs4_0020 | false=>bs4_0021)⟩
theorem check90 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) 0 7) 5 2) 1 3) (upperCut (upperCut (fun _ => tri 6) 0 7) 1 3) tree90 = true :=
  by decide +kernel

def tree91 : Cover := (.four [3,2,1,1,1,1,1])
theorem support91 : Supported 4 tree91 := (fun | true=>bs4_0007 | false=>bs4_0008)
theorem check91 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) 0 7) 1 4) (upperCut (fun _ => tri 6) 0 7) tree91 = true :=
  by decide +kernel

def tree93 : Cover := (.fork 4 1 (.four [3,2,1,1,1,1,1]) (.fork 1 2 (.fork 5 1 (.four [3,2,1,1,1,1,1]) (.fork 6 1 (.four [3,2,1,1,1,1,1]) (.kernel 0 [8,2,2,2,2,2,2,1] []))) (.four [3,2,1,1,1,1,1])))
theorem support93 : Supported 4 tree93 := ⟨(fun | true=>bs4_0007 | false=>bs4_0008),⟨⟨(fun | true=>bs4_0007 | false=>bs4_0008),⟨(fun | true=>bs4_0007 | false=>bs4_0008),trivial⟩⟩,(fun | true=>bs4_0007 | false=>bs4_0008)⟩⟩
theorem check93 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) 0 7) 0 8) (upperCut (fun _ => tri 6) 0 8) tree93 = true :=
  by decide +kernel

def tree94 : Cover := (.four [3,2,1,1,1,1,1])
theorem support94 : Supported 4 tree94 := (fun | true=>bs4_0007 | false=>bs4_0008)
theorem check94 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) 0 7) 0 8) 0 9) (fun _ => tri 6) tree94 = true :=
  by decide +kernel

end
end KiwiLean.S0047.BaseCert.Six
