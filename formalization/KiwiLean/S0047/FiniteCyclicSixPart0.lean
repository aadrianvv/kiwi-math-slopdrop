import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.FiniteCyclicSixSeeds

namespace KiwiLean.S0047.BaseCert.Six
noncomputable section
open OAI.Saxl Cut
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def tree7 : Cover := (.four [6,3,1])
theorem support7 : Supported 4 tree7 := (fun | true=>bs4_0022 | false=>bs4_0023)
theorem check7 : guardTree 6 exceptions startLo (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 3 2) 2 3) 0 7) 1 5) 6 1) tree7 = true :=
  by decide +kernel

def tree8 : Cover := (.fork 0 6 (.fork 0 5 (.kernel 0 [5,5,3,2,2,2,2] []) (.fork 1 4 (.kernel 0 [6,4,3,2,2,2,2] []) (.kernel 0 [6,5,2,2,2,2,2] []))) (.fork 1 3 (.kernel 0 [7,3,3,2,2,2,2] []) (.kernel 0 [7,4,2,2,2,2,2] [])))
theorem support8 : Supported 4 tree8 := ⟨⟨trivial,⟨trivial,trivial⟩⟩,⟨trivial,trivial⟩⟩
theorem check8 : guardTree 6 exceptions (lowerCut startLo 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 3 2) 2 3) 0 7) 1 5) tree8 = true :=
  by decide +kernel

def tree9 : Cover := (.four [6,3,1])
theorem support9 : Supported 4 tree9 := (fun | true=>bs4_0022 | false=>bs4_0023)
theorem check9 : guardTree 6 exceptions (lowerCut startLo 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 3 2) 2 3) 0 7) tree9 = true :=
  by decide +kernel

def tree10 : Cover := (.fork 2 2 (.fork 1 6 (.fork 5 1 (.four [8,1,1]) (.fork 1 3 (.kernel 0 [8,3,2,2,2,2,2] []) (.four [7,2,1]))) (.four [8,1,1])) (.four [7,2,1]))
theorem support10 : Supported 4 tree10 := ⟨⟨⟨(fun | true=>extra1 | false=>bs4_0026),⟨trivial,(fun | true=>extra2 | false=>bs4_0025)⟩⟩,(fun | true=>extra1 | false=>bs4_0026)⟩,(fun | true=>extra2 | false=>bs4_0025)⟩
theorem check10 : guardTree 6 exceptions (lowerCut startLo 0 8) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 3 2) 2 3) tree10 = true :=
  by decide +kernel

def tree12 : Cover := (.fork 1 5 (.fork 1 4 (.fork 5 1 (.four [7,2,1]) (.fork 0 5 (.kernel 0 [5,4,4,2,2,2,2] []) (.four [6,3,1]))) (.four [5,4,1])) (.four [6,3,1]))
theorem support12 : Supported 4 tree12 := ⟨⟨⟨(fun | true=>extra2 | false=>bs4_0025),⟨trivial,(fun | true=>bs4_0022 | false=>bs4_0023)⟩⟩,(fun | true=>bs4_0017 | false=>bs4_0018)⟩,(fun | true=>bs4_0022 | false=>bs4_0023)⟩
theorem check12 : guardTree 6 exceptions (lowerCut startLo 2 4) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 3 2) 2 4) tree12 = true :=
  by decide +kernel

def tree13 : Cover := (.four [5,4,1])
theorem support13 : Supported 4 tree13 := (fun | true=>bs4_0017 | false=>bs4_0018)
theorem check13 : guardTree 6 exceptions (lowerCut (lowerCut startLo 2 4) 2 5) (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 3 2) tree13 = true :=
  by decide +kernel

def tree19 : Cover := (.fork 0 4 (.fork 0 3 (.kernel 0 [3,3,3,3,3,3,3] []) (.kernel 0 [4,3,3,3,3,3,2] [])) (.fork 5 2 (.kernel 0 [5,3,3,3,3,2,2] []) (.four [5,3,1,1])))
theorem support19 : Supported 4 tree19 := ⟨⟨trivial,trivial⟩,⟨trivial,(fun | true=>bs4_0015 | false=>bs4_0016)⟩⟩
theorem check19 : guardTree 6 exceptions (lowerCut startLo 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 1 4) 2 3) 1 3) 0 6) 0 5) tree19 = true :=
  by decide +kernel

def tree20 : Cover := (.fork 4 2 (.kernel 0 [6,3,3,3,2,2,2] []) (.four [6,3,1]))
theorem support20 : Supported 4 tree20 := ⟨trivial,(fun | true=>bs4_0022 | false=>bs4_0023)⟩
theorem check20 : guardTree 6 exceptions (lowerCut (lowerCut startLo 3 3) 0 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 1 4) 2 3) 1 3) 0 6) tree20 = true :=
  by decide +kernel

def tree21 : Cover := (.four [7,2,1])
theorem support21 : Supported 4 tree21 := (fun | true=>extra2 | false=>bs4_0025)
theorem check21 : guardTree 6 exceptions (lowerCut (lowerCut startLo 3 3) 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 1 4) 2 3) 1 3) tree21 = true :=
  by decide +kernel

def tree23 : Cover := (.fork 0 5 (.fork 0 4 (.fork 5 2 (.kernel 0 [4,4,3,3,3,2,2] []) (.four [4,4,1,1])) (.fork 4 2 (.kernel 0 [5,4,3,3,2,2,2] []) (.four [5,4,1]))) (.four [6,3,1]))
theorem support23 : Supported 4 tree23 := ⟨⟨⟨trivial,(fun | true=>bs4_0011 | false=>bs4_0012)⟩,⟨trivial,(fun | true=>bs4_0017 | false=>bs4_0018)⟩⟩,(fun | true=>bs4_0022 | false=>bs4_0023)⟩
theorem check23 : guardTree 6 exceptions (lowerCut (lowerCut startLo 3 3) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 1 4) 2 3) 0 6) tree23 = true :=
  by decide +kernel

def tree24 : Cover := (.four [7,2,1])
theorem support24 : Supported 4 tree24 := (fun | true=>extra2 | false=>bs4_0025)
theorem check24 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 3 3) 1 4) 0 7) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 1 4) 2 3) tree24 = true :=
  by decide +kernel

def tree25 : Cover := (.fork 0 5 (.fork 0 4 (.fork 3 3 (.fork 4 2 (.kernel 0 [4,4,4,3,2,2,2] []) (.four [4,4,1,1])) (.four [4,4,1,1])) (.four [5,4,1])) (.four [6,3,1]))
theorem support25 : Supported 4 tree25 := ⟨⟨⟨⟨trivial,(fun | true=>bs4_0011 | false=>bs4_0012)⟩,(fun | true=>bs4_0011 | false=>bs4_0012)⟩,(fun | true=>bs4_0017 | false=>bs4_0018)⟩,(fun | true=>bs4_0022 | false=>bs4_0023)⟩
theorem check25 : guardTree 6 exceptions (lowerCut (lowerCut startLo 3 3) 2 4) (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 1 4) tree25 = true :=
  by decide +kernel

def tree26 : Cover := (.four [5,4,1])
theorem support26 : Supported 4 tree26 := (fun | true=>bs4_0017 | false=>bs4_0018)
theorem check26 : guardTree 6 exceptions (lowerCut (lowerCut startLo 3 3) 1 5) (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) tree26 = true :=
  by decide +kernel

def tree29 : Cover := (.four [8,1,1])
theorem support29 : Supported 4 tree29 := (fun | true=>extra1 | false=>bs4_0026)
theorem check29 : guardTree 6 exceptions (lowerCut startLo 0 9) (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 1 4) 5 0) tree29 = true :=
  by decide +kernel

def tree31 : Cover := (.fork 1 3 (.fork 0 9 (.fork 5 1 (.four [8,1,1]) (.fork 1 2 (.kernel 0 [9,2,2,2,2,2,2] []) (.four [7,2,1]))) (.four [7,2,1])) (.four [7,2,1]))
theorem support31 : Supported 4 tree31 := ⟨⟨⟨(fun | true=>extra1 | false=>bs4_0026),⟨trivial,(fun | true=>extra2 | false=>bs4_0025)⟩⟩,(fun | true=>extra2 | false=>bs4_0025)⟩,(fun | true=>extra2 | false=>bs4_0025)⟩
theorem check31 : guardTree 6 exceptions (lowerCut (lowerCut startLo 0 9) 5 1) (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 1 4) 0 10) tree31 = true :=
  by decide +kernel

def tree32 : Cover := (.fork 0 12 (.four [7,2,1]) (.four [8,1,1]))
theorem support32 : Supported 4 tree32 := ⟨(fun | true=>extra2 | false=>bs4_0025),(fun | true=>extra1 | false=>bs4_0026)⟩
theorem check32 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 0 9) 5 1) 0 11) (upperCut (upperCut (fun _ => tri 6) 7 0) 1 4) tree32 = true :=
  by decide +kernel

def tree33 : Cover := (.four [8,1,1])
theorem support33 : Supported 4 tree33 := (fun | true=>extra1 | false=>bs4_0026)
theorem check33 : guardTree 6 exceptions (lowerCut (lowerCut startLo 0 9) 1 5) (upperCut (fun _ => tri 6) 7 0) tree33 = true :=
  by decide +kernel

def tree40 : Cover := (.kernel 3 [3,2,2,2,2,2,2,1,1] [3,3,3,3,2,2,2,2,2,2])
theorem support40 : Supported 4 tree40 := trivial
theorem check40 : guardTree 6 exceptions (lowerCut startLo 7 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) 0 4) 1 3) 0 3) 4 2) tree40 = true :=
  by decide +kernel

def tree41 : Cover := (.fork 5 2 (.fork 6 1 (.four [3,2,1,1,1,1,1]) (.fork 7 1 (.kernel 0 [3,3,3,3,3,2,2,1,1] []) (.kernel 0 [3,3,3,3,3,2,2,2] []))) (.fork 6 1 (.kernel 0 [3,3,3,3,3,3,1,1,1] []) (.kernel 0 [3,3,3,3,3,3,2,1] [])))
theorem support41 : Supported 4 tree41 := ⟨⟨(fun | true=>bs4_0007 | false=>bs4_0008),⟨trivial,trivial⟩⟩,⟨trivial,trivial⟩⟩
theorem check41 : guardTree 6 exceptions (lowerCut (lowerCut startLo 7 1) 4 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) 0 4) 1 3) 0 3) tree41 = true :=
  by decide +kernel

def tree42 : Cover := (.fork 3 2 (.kernel 3 [4,2,2,2,2,2,2,1,1] [4,3,3,2,2,2,2,2,2,1]) (.fork 4 2 (.kernel 3 [4,3,3,3,2,2,1,1] [4,3,3,3,2,2,2,2,1,1]) (.fork 8 0 (.fork 5 2 (.kernel 0 [4,3,3,3,3,2,2,1] []) (.kernel 0 [4,3,3,3,3,3,1,1] [])) (.four [3,2,1,1,1,1,1]))))
theorem support42 : Supported 4 tree42 := ⟨trivial,⟨trivial,⟨⟨trivial,trivial⟩,(fun | true=>bs4_0007 | false=>bs4_0008)⟩⟩⟩
theorem check42 : guardTree 6 exceptions (lowerCut (lowerCut startLo 7 1) 0 4) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) 0 4) 1 3) tree42 = true :=
  by decide +kernel

def tree45 : Cover := (.fork 2 2 (.fork 7 1 (.kernel 0 [4,4,2,2,2,2,2,1,1,1] []) (.kernel 0 [4,4,2,2,2,2,2,2,1] [])) (.fork 6 1 (.four [3,2,1,1,1,1,1]) (.fork 7 1 (.kernel 0 [4,4,3,2,2,2,2,1,1] []) (.kernel 0 [4,4,3,2,2,2,2,2] []))))
theorem support45 : Supported 4 tree45 := ⟨⟨trivial,trivial⟩,⟨(fun | true=>bs4_0007 | false=>bs4_0008),⟨trivial,trivial⟩⟩⟩
theorem check45 : guardTree 6 exceptions (lowerCut (lowerCut startLo 7 1) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) 0 4) 2 3) 3 2) tree45 = true :=
  by decide +kernel

def tree46 : Cover := (.fork 4 2 (.fork 5 1 (.four [3,2,1,1,1,1,1]) (.fork 6 1 (.four [3,2,1,1,1,1,1]) (.kernel 0 [4,4,3,3,2,2,2,1] []))) (.four [3,2,1,1,1,1,1]))
theorem support46 : Supported 4 tree46 := ⟨⟨(fun | true=>bs4_0007 | false=>bs4_0008),⟨(fun | true=>bs4_0007 | false=>bs4_0008),trivial⟩⟩,(fun | true=>bs4_0007 | false=>bs4_0008)⟩
theorem check46 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 1 4) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) 0 4) 2 3) tree46 = true :=
  by decide +kernel

def tree47 : Cover := (.fork 8 0 (.fork 5 1 (.four [4,4,1,1]) (.fork 3 2 (.kernel 0 [4,4,4,2,2,2,2,1] []) (.four [4,4,1,1]))) (.four [3,2,1,1,1,1,1]))
theorem support47 : Supported 4 tree47 := ⟨⟨(fun | true=>bs4_0011 | false=>bs4_0012),⟨trivial,(fun | true=>bs4_0011 | false=>bs4_0012)⟩⟩,(fun | true=>bs4_0007 | false=>bs4_0008)⟩
theorem check47 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 1 4) 2 4) (upperCut (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) 0 4) tree47 = true :=
  by decide +kernel

def tree49 : Cover := (.four [3,2,1,1,1,1,1])
theorem support49 : Supported 4 tree49 := (fun | true=>bs4_0007 | false=>bs4_0008)
theorem check49 : guardTree 6 exceptions (lowerCut (lowerCut startLo 7 1) 0 5) (upperCut (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) 5 1) tree49 = true :=
  by decide +kernel

def tree51 : Cover := (.fork 2 2 (.kernel 3 [5,2,2,2,2,2,2,1,1] [5,3,2,2,2,2,2,2,2,1]) (.fork 3 2 (.kernel 3 [5,3,3,2,2,2,1,1] [5,3,3,2,2,2,2,2,1,1]) (.fork 4 2 (.kernel 3 [5,3,3,3,2,2,1,1] [5,3,3,3,2,2,2,1,1]) (.four [5,3,1,1]))))
theorem support51 : Supported 4 tree51 := ⟨trivial,⟨trivial,⟨trivial,(fun | true=>bs4_0015 | false=>bs4_0016)⟩⟩⟩
theorem check51 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 0 5) 5 2) (upperCut (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) 1 3) tree51 = true :=
  by decide +kernel

def tree53 : Cover := (.fork 1 4 (.fork 6 1 (.four [3,2,1,1,1,1,1]) (.fork 7 1 (.kernel 0 [5,4,2,2,2,2,2,1,1] []) (.kernel 0 [5,4,2,2,2,2,2,2] []))) (.fork 6 1 (.four [3,2,1,1,1,1,1]) (.kernel 0 [5,5,2,2,2,2,2,1] [])))
theorem support53 : Supported 4 tree53 := ⟨⟨(fun | true=>bs4_0007 | false=>bs4_0008),⟨trivial,trivial⟩⟩,⟨(fun | true=>bs4_0007 | false=>bs4_0008),trivial⟩⟩
theorem check53 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 5) 5 2) 1 4) (upperCut (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) 2 2) tree53 = true :=
  by decide +kernel

def tree54 : Cover := (.fork 1 4 (.fork 2 3 (.fork 3 2 (.fork 6 1 (.four [3,2,1,1,1,1,1]) (.kernel 0 [5,4,3,2,2,2,2,1] [])) (.four [5,3,1,1])) (.four [5,3,1,1])) (.four [5,3,1,1]))
theorem support54 : Supported 4 tree54 := ⟨⟨⟨⟨(fun | true=>bs4_0007 | false=>bs4_0008),trivial⟩,(fun | true=>bs4_0015 | false=>bs4_0016)⟩,(fun | true=>bs4_0015 | false=>bs4_0016)⟩,(fun | true=>bs4_0015 | false=>bs4_0016)⟩
theorem check54 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 5) 5 2) 1 4) 2 3) (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) tree54 = true :=
  by decide +kernel

def tree57 : Cover := (.fork 12 0 (.four [3,1,1,1,1,1,1,1]) (.fork 0 4 (.kernel 2 [3,3,2,1,1,1,1,1,1,1,1,1,1] [4,4,3,3,1,1,1,1,1,1,1,1,1,1]) (.fork 1 3 (.kernel 2 [5,2,2,1,1,1,1,1,1,1,1,1,1] [5,3,3,2,1,1,1,1,1,1,1,1,1,1]) (.fork 1 4 (.kernel 2 [5,4,1,1,1,1,1,1,1,1,1,1,1] [5,4,2,1,1,1,1,1,1,1,1,1,1,1]) (.four [2,1,1,1,1,1,1,1,1])))))
theorem support57 : Supported 4 tree57 := ⟨(fun | true=>bs4_0005 | false=>bs4_0006),⟨trivial,⟨trivial,⟨trivial,(fun | true=>bs4_0001 | false=>bs4_0002)⟩⟩⟩⟩
theorem check57 : guardTree 6 exceptions (lowerCut (lowerCut startLo 7 1) 10 1) (upperCut (upperCut (upperCut (fun _ => tri 6) 0 5) 4 1) 14 0) tree57 = true :=
  by decide +kernel

def tree58 : Cover := (.kernel 2 [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
theorem support58 : Supported 4 tree58 := trivial
theorem check58 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 10 1) 14 1) (upperCut (upperCut (fun _ => tri 6) 0 5) 4 1) tree58 = true :=
  by decide +kernel

def tree61 : Cover := (.fork 0 2 (.fork 7 1 (.kernel 2 [2,2,2,2,2,1,1,1,1,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.fork 8 1 (.kernel 2 [2,2,2,2,2,2,2,2,1,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1]) (.fork 9 1 (.kernel 2 [2,2,2,2,2,2,2,2,2,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1]) (.kernel 0 [2,2,2,2,2,2,2,2,2,2,1] [])))) (.kernel 2 [3,2,2,2,2,1,1,1,1,1,1] [3,2,2,2,2,2,2,2,2,1,1,1,1,1,1]))
theorem support61 : Supported 4 tree61 := ⟨⟨trivial,⟨trivial,⟨trivial,trivial⟩⟩⟩,trivial⟩
theorem check61 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 10 1) 4 2) (upperCut (upperCut (upperCut (fun _ => tri 6) 0 5) 0 3) 1 2) tree61 = true :=
  by decide +kernel

def tree62 : Cover := (.kernel 2 [3,3,2,2,2,1,1,1,1,1,1] [3,3,3,3,3,2,2,2,1,1,1,1,1,1])
theorem support62 : Supported 4 tree62 := trivial
theorem check62 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 10 1) 4 2) 1 3) (upperCut (upperCut (fun _ => tri 6) 0 5) 0 3) tree62 = true :=
  by decide +kernel

def tree63 : Cover := (.kernel 2 [4,2,2,2,2,1,1,1,1,1,1] [5,4,3,3,2,2,2,2,1,1,1,1,1,1])
theorem support63 : Supported 4 tree63 := trivial
theorem check63 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 10 1) 4 2) 0 4) (upperCut (fun _ => tri 6) 0 5) tree63 = true :=
  by decide +kernel

end
end KiwiLean.S0047.BaseCert.Six
