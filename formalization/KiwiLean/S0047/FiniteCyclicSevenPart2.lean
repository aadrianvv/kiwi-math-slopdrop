import KiwiLean.S0047.BaseSigned5_000
import KiwiLean.S0047.BaseSigned5_001
import KiwiLean.S0047.BaseSigned5_002
import KiwiLean.S0047.BaseSigned5_003
import KiwiLean.S0047.BaseSigned5_004
import KiwiLean.S0047.BaseSigned5_005
import KiwiLean.S0047.FiniteCyclicSevenSeeds

namespace KiwiLean.S0047.BaseCert.Seven
noncomputable section
open OAI.Saxl Cut
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def tree130 : Cover := (.fork 0 13 (.fork 0 12 (.fork 1 6 (.four [6,1,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1])) (.fork 1 5 (.four [7,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1]))) (.four [8,1,1,1,1,1,1,1]))
theorem support130 : Supported 5 tree130 := ⟨⟨⟨(fun | true=>bs5_0103 | false=>bs5_0104),(fun | true=>bs5_0193 | false=>bs5_0194)⟩,⟨(fun | true=>bs5_0148 | false=>bs5_0149),(fun | true=>bs5_0193 | false=>bs5_0194)⟩⟩,(fun | true=>bs5_0176 | false=>bs5_0177)⟩
theorem check130 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 0 12) 1 4) (upperCut (upperCut (fun _ => tri 7) 2 3) 3 1) tree130 = true :=
  by decide +kernel

def tree132 : Cover := (.fork 2 2 (.fork 1 5 (.fork 1 4 (.fork 5 1 (.four [8,1,1,1,1,1,1,1]) (.four [7,2,2,2,1,1])) (.four [7,2,2,1,1,1,1])) (.four [9,2,1,1,1,1])) (.four [7,2,2,1,1,1,1]))
theorem support132 : Supported 5 tree132 := ⟨⟨⟨⟨(fun | true=>bs5_0176 | false=>bs5_0177),(fun | true=>bs5_0154 | false=>bs5_0155)⟩,(fun | true=>bs5_0152 | false=>bs5_0153)⟩,(fun | true=>bs5_0195 | false=>bs5_0196)⟩,(fun | true=>bs5_0152 | false=>bs5_0153)⟩
theorem check132 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 0 12) 1 4) 3 2) (upperCut (upperCut (fun _ => tri 7) 2 3) 0 12) tree132 = true :=
  by decide +kernel

def tree133 : Cover := (.four [7,2,2,1,1,1,1])
theorem support133 : Supported 5 tree133 := (fun | true=>bs5_0152 | false=>bs5_0153)
theorem check133 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 0 12) 1 4) 3 2) 0 13) (upperCut (fun _ => tri 7) 2 3) tree133 = true :=
  by decide +kernel

def tree135 : Cover := (.fork 1 6 (.fork 1 5 (.fork 0 10 (.fork 2 4 (.four [4,4,4,3]) (.four [5,5,5])) (.four [10,3,2])) (.four [6,6,3])) (.four [7,6,2]))
theorem support135 : Supported 5 tree135 := ⟨⟨⟨⟨(fun | true=>bs5_0055 | false=>bs5_0056),(fun | true=>bs5_0101 | false=>bs5_0102)⟩,(fun | true=>extra2 | false=>extra3)⟩,(fun | true=>bs5_0146 | false=>bs5_0147)⟩,(fun | true=>extra8 | false=>bs5_0175)⟩
theorem check135 : guardTree 7 exceptions (lowerCut startLo 2 4) (upperCut (fun _ => tri 7) 7 0) tree135 = true :=
  by decide +kernel

def tree141 : Cover := (.fork 15 0 (.four [4,2,1,1,1,1,1,1,1,1,1]) (.fork 3 1 (.fork 0 5 (.fork 1 4 (.kernel 2 [4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] [5,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (.four [3,1,1,1,1,1,1,1,1,1,1,1,1])) (.four [3,1,1,1,1,1,1,1,1,1,1,1,1])) (.kernel 2 [4,4,4,2,1,1,1,1,1,1,1,1,1,1,1,1] [6,5,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1])))
theorem support141 : Supported 5 tree141 := ⟨(fun | true=>bs5_0029 | false=>bs5_0030),⟨⟨⟨trivial,(fun | true=>bs5_0011 | false=>bs5_0012)⟩,(fun | true=>bs5_0011 | false=>bs5_0012)⟩,trivial⟩⟩
theorem check141 : guardTree 7 exceptions (lowerCut (lowerCut startLo 2 4) 7 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 5 1) 1 5) 0 7) 3 3) 3 2) tree141 = true :=
  by decide +kernel

def tree142 : Cover := (.fork 13 0 (.four [5,3,1,1,1,1,1,1,1]) (.four [3,1,1,1,1,1,1,1,1,1,1,1,1]))
theorem support142 : Supported 5 tree142 := ⟨(fun | true=>bs5_0064 | false=>bs5_0065),(fun | true=>bs5_0011 | false=>bs5_0012)⟩
theorem check142 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 5 1) 1 5) 0 7) 3 3) tree142 = true :=
  by decide +kernel

def tree144 : Cover := (.fork 4 1 (.fork 2 4 (.four [4,1,1,1,1,1,1,1,1,1,1,1]) (.four [5,3,1,1,1,1,1,1,1])) (.fork 2 4 (.four [4,2,1,1,1,1,1,1,1,1,1]) (.four [5,3,2,1,1,1,1,1])))
theorem support144 : Supported 5 tree144 := ⟨⟨(fun | true=>bs5_0027 | false=>bs5_0028),(fun | true=>bs5_0064 | false=>bs5_0065)⟩,⟨(fun | true=>bs5_0029 | false=>bs5_0030),(fun | true=>bs5_0066 | false=>bs5_0067)⟩⟩
theorem check144 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 3 4) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 5 1) 1 5) 0 7) 4 2) tree144 = true :=
  by decide +kernel

def tree145 : Cover := (.fork 4 3 (.fork 2 4 (.four [4,3,1,1,1,1,1,1,1,1]) (.four [5,5,1,1,1,1,1])) (.fork 0 5 (.fork 2 4 (.four [4,3,2,1,1,1,1,1,1]) (.four [5,5,2,1,1,1])) (.four [6,4,1,1,1,1,1])))
theorem support145 : Supported 5 tree145 := ⟨⟨(fun | true=>bs5_0035 | false=>bs5_0036),(fun | true=>extra9 | false=>extra10)⟩,⟨⟨(fun | true=>bs5_0037 | false=>bs5_0038),(fun | true=>bs5_0091 | false=>bs5_0092)⟩,(fun | true=>bs5_0126 | false=>bs5_0127)⟩⟩
theorem check145 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 3 4) 4 3) (upperCut (upperCut (upperCut (fun _ => tri 7) 5 1) 1 5) 0 7) tree145 = true :=
  by decide +kernel

def tree147 : Cover := (.fork 10 0 (.four [8,3,1,1,1,1]) (.four [4,2,1,1,1,1,1,1,1,1,1]))
theorem support147 : Supported 5 tree147 := ⟨(fun | true=>bs5_0184 | false=>bs5_0185),(fun | true=>bs5_0029 | false=>bs5_0030)⟩
theorem check147 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 0 8) (upperCut (upperCut (upperCut (fun _ => tri 7) 5 1) 1 5) 0 9) tree147 = true :=
  by decide +kernel

def tree148 : Cover := (.fork 1 4 (.fork 3 2 (.fork 0 11 (.four [7,1,1,1,1,1,1,1,1]) (.four [9,1,1,1,1,1,1])) (.four [9,1,1,1,1,1,1])) (.four [8,1,1,1,1,1,1,1]))
theorem support148 : Supported 5 tree148 := ⟨⟨⟨(fun | true=>bs5_0148 | false=>bs5_0149),(fun | true=>bs5_0193 | false=>bs5_0194)⟩,(fun | true=>bs5_0193 | false=>bs5_0194)⟩,(fun | true=>bs5_0176 | false=>bs5_0177)⟩
theorem check148 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 0 8) 0 10) (upperCut (upperCut (fun _ => tri 7) 5 1) 1 5) tree148 = true :=
  by decide +kernel

def tree150 : Cover := (.fork 0 8 (.fork 0 7 (.fork 11 0 (.four [6,4,1,1,1,1,1]) (.four [4,2,1,1,1,1,1,1,1,1,1])) (.fork 9 0 (.four [8,4,1,1,1]) (.four [7,1,1,1,1,1,1,1,1]))) (.four [8,1,1,1,1,1,1,1]))
theorem support150 : Supported 5 tree150 := ⟨⟨⟨(fun | true=>bs5_0126 | false=>bs5_0127),(fun | true=>bs5_0029 | false=>bs5_0030)⟩,⟨(fun | true=>extra11 | false=>bs5_0190),(fun | true=>bs5_0148 | false=>bs5_0149)⟩⟩,(fun | true=>bs5_0176 | false=>bs5_0177)⟩
theorem check150 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 1 6) (upperCut (upperCut (fun _ => tri 7) 5 1) 3 2) tree150 = true :=
  by decide +kernel

def tree151 : Cover := (.fork 4 1 (.fork 3 3 (.fork 1 6 (.fork 0 7 (.four [6,2,1,1,1,1,1,1,1]) (.four [8,2,1,1,1,1,1])) (.four [7,3,1,1,1,1,1])) (.four [6,3,1,1,1,1,1,1])) (.four [6,3,1,1,1,1,1,1]))
theorem support151 : Supported 5 tree151 := ⟨⟨⟨⟨(fun | true=>bs5_0105 | false=>bs5_0106),(fun | true=>bs5_0178 | false=>bs5_0179)⟩,(fun | true=>bs5_0158 | false=>bs5_0159)⟩,(fun | true=>bs5_0113 | false=>bs5_0114)⟩,(fun | true=>bs5_0113 | false=>bs5_0114)⟩
theorem check151 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 1 6) 3 3) (upperCut (fun _ => tri 7) 5 1) tree151 = true :=
  by decide +kernel

def tree154 : Cover := (.four [5,4,2,2,2])
theorem support154 : Supported 5 tree154 := (fun | true=>bs5_0081 | false=>bs5_0082)
theorem check154 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) (upperCut (upperCut (fun _ => tri 7) 4 2) 9 0) tree154 = true :=
  by decide +kernel

def tree157 : Cover := (.fork 7 1 (.fork 0 6 (.kernel 2 [4,4,4,2,2,2,1,1,1,1,1,1,1] [6,4,4,2,2,2,2,1,1,1,1,1,1,1,1,1]) (.four [5,2,2,1,1,1,1,1,1])) (.fork 0 5 (.kernel 3 [4,4,4,2,2,2,2,2,1,1,1] [5,4,4,2,2,2,2,2,2,2,2,1,1,1]) (.fork 0 6 (.kernel 3 [6,4,4,2,2,2,2,2,1,1] [6,4,4,2,2,2,2,2,2,2,1,1]) (.four [5,2,2,2,2,1,1]))))
theorem support157 : Supported 5 tree157 := ⟨⟨trivial,(fun | true=>bs5_0060 | false=>bs5_0061)⟩,⟨trivial,⟨trivial,(fun | true=>bs5_0062 | false=>bs5_0063)⟩⟩⟩
theorem check157 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 9 1) (upperCut (upperCut (upperCut (fun _ => tri 7) 4 2) 3 2) 1 4) tree157 = true :=
  by decide +kernel

def tree159 : Cover := (.four [5,2,1,1,1,1,1,1,1,1])
theorem support159 : Supported 5 tree159 := (fun | true=>bs5_0058 | false=>bs5_0059)
theorem check159 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 9 1) 1 5) (upperCut (upperCut (upperCut (fun _ => tri 7) 4 2) 3 2) 6 1) tree159 = true :=
  by decide +kernel

def tree161 : Cover := (.four [5,2,2,1,1,1,1,1,1])
theorem support161 : Supported 5 tree161 := (fun | true=>bs5_0060 | false=>bs5_0061)
theorem check161 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 9 1) 1 5) 6 2) (upperCut (upperCut (upperCut (fun _ => tri 7) 4 2) 3 2) 7 1) tree161 = true :=
  by decide +kernel

def tree162 : Cover := (.fork 0 5 (.fork 2 4 (.fork 8 1 (.four [4,2,2,2,1,1,1,1,1]) (.fork 9 1 (.four [5,2,2,2,2,1,1]) (.kernel 0 [5,5,4,2,2,2,2,2,2,2] []))) (.four [5,2,2,2,2,1,1])) (.four [5,2,2,2,2,1,1]))
theorem support162 : Supported 5 tree162 := ⟨⟨⟨(fun | true=>bs5_0033 | false=>bs5_0034),⟨(fun | true=>bs5_0062 | false=>bs5_0063),trivial⟩⟩,(fun | true=>bs5_0062 | false=>bs5_0063)⟩,(fun | true=>bs5_0062 | false=>bs5_0063)⟩
theorem check162 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 9 1) 1 5) 6 2) 7 2) (upperCut (upperCut (fun _ => tri 7) 4 2) 3 2) tree162 = true :=
  by decide +kernel

def tree166 : Cover := (.fork 8 1 (.four [5,4,2,2,1,1]) (.fork 3 3 (.fork 1 4 (.kernel 3 [5,4,4,3,2,2,2,2,2,2] [5,4,4,3,2,2,2,2,2,2]) (.four [5,3,2,2,2,1])) (.kernel 3 [4,4,4,4,2,2,2,2,2,1] [5,4,4,4,2,2,2,2,2,2])))
theorem support166 : Supported 5 tree166 := ⟨(fun | true=>bs5_0079 | false=>bs5_0080),⟨⟨trivial,(fun | true=>bs5_0068 | false=>bs5_0069)⟩,trivial⟩⟩
theorem check166 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 9 1) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 4 2) 0 5) 11 0) 10 0) tree166 = true :=
  by decide +kernel

def tree167 : Cover := (.fork 1 4 (.kernel 3 [4,4,4,3,2,2,2,2,1,1,1] [5,4,4,4,2,2,2,2,2,2,1]) (.four [5,3,2,2,1,1,1]))
theorem support167 : Supported 5 tree167 := ⟨trivial,(fun | true=>extra12 | false=>extra13)⟩
theorem check167 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 9 1) 3 3) 10 1) (upperCut (upperCut (upperCut (fun _ => tri 7) 4 2) 0 5) 11 0) tree167 = true :=
  by decide +kernel

def tree168 : Cover := (.fork 0 4 (.kernel 3 [4,4,4,3,2,2,1,1,1,1,1,1] [4,4,4,4,2,2,2,2,2,1,1,1,1,1,1]) (.four [3,2,2,2,1,1,1,1,1,1]))
theorem support168 : Supported 5 tree168 := ⟨trivial,(fun | true=>bs5_0017 | false=>bs5_0018)⟩
theorem check168 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 9 1) 3 3) 11 1) (upperCut (upperCut (fun _ => tri 7) 4 2) 0 5) tree168 = true :=
  by decide +kernel

def tree169 : Cover := (.four [3,2,2,2,2,1,1,1,1])
theorem support169 : Supported 5 tree169 := (fun | true=>bs5_0019 | false=>bs5_0020)
theorem check169 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 9 1) 3 3) 0 6) (upperCut (fun _ => tri 7) 4 2) tree169 = true :=
  by decide +kernel

def tree172 : Cover := (.fork 7 1 (.four [4,4,4,2,1]) (.fork 8 0 (.four [4,4,4,3]) (.four [4,3,3,3,2])))
theorem support172 : Supported 5 tree172 := ⟨(fun | true=>extra14 | false=>extra15),⟨(fun | true=>bs5_0055 | false=>bs5_0056),(fun | true=>bs5_0045 | false=>bs5_0046)⟩⟩
theorem check172 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 4 3) (upperCut (upperCut (fun _ => tri 7) 0 5) 9 0) tree172 = true :=
  by decide +kernel

def tree175 : Cover := (.fork 7 1 (.four [4,2,2,1,1,1,1,1,1,1]) (.fork 0 4 (.kernel 3 [4,4,4,3,3,2,2,2,1,1] [4,4,4,3,3,2,2,2,2,2,1,1]) (.four [5,2,2,2,2,1,1])))
theorem support175 : Supported 5 tree175 := ⟨(fun | true=>bs5_0031 | false=>bs5_0032),⟨trivial,(fun | true=>bs5_0062 | false=>bs5_0063)⟩⟩
theorem check175 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 4 3) 9 1) (upperCut (upperCut (upperCut (fun _ => tri 7) 0 5) 3 3) 5 2) tree175 = true :=
  by decide +kernel

def tree177 : Cover := (.fork 7 1 (.fork 6 1 (.kernel 2 [4,4,4,3,3,3,1,1,1,1,1,1,1] [4,4,4,3,3,3,1,1,1,1,1,1,1]) (.fork 6 2 (.kernel 3 [4,4,4,3,3,3,2,1,1,1,1,1] [4,4,4,3,3,3,2,1,1,1,1,1]) (.four [4,4,3,1,1,1,1]))) (.fork 6 2 (.kernel 3 [4,4,4,3,3,3,2,2,1,1] [4,4,4,3,3,3,2,2,2,1,1]) (.four [4,4,3,2,1,1])))
theorem support177 : Supported 5 tree177 := ⟨⟨trivial,⟨trivial,(fun | true=>bs5_0047 | false=>bs5_0048)⟩⟩,⟨trivial,(fun | true=>bs5_0049 | false=>bs5_0050)⟩⟩
theorem check177 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 4 3) 9 1) 5 3) (upperCut (upperCut (upperCut (fun _ => tri 7) 0 5) 3 3) 0 4) tree177 = true :=
  by decide +kernel

def tree178 : Cover := (.fork 1 4 (.fork 10 0 (.four [5,3,3,2,1,1]) (.kernel 3 [5,4,4,3,3,3,1,1,1,1,1] [5,4,4,3,3,3,2,1,1,1,1,1])) (.four [5,4,2,1,1,1,1]))
theorem support178 : Supported 5 tree178 := ⟨⟨(fun | true=>bs5_0072 | false=>bs5_0073),trivial⟩,(fun | true=>extra16 | false=>extra17)⟩
theorem check178 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 4 3) 9 1) 5 3) 0 5) (upperCut (upperCut (fun _ => tri 7) 0 5) 3 3) tree178 = true :=
  by decide +kernel

def tree180 : Cover := (.fork 5 2 (.fork 4 3 (.kernel 3 [4,4,4,4,3,2,1,1,1,1] [4,4,4,4,3,2,2,2,2,1,1,1,1]) (.four [4,2,2,2,1,1,1,1,1])) (.fork 4 3 (.fork 10 0 (.four [4,4,3,2,1,1]) (.four [4,3,2,1,1,1,1,1,1])) (.four [4,4,3,1,1,1,1])))
theorem support180 : Supported 5 tree180 := ⟨⟨trivial,(fun | true=>bs5_0033 | false=>bs5_0034)⟩,⟨⟨(fun | true=>bs5_0049 | false=>bs5_0050),(fun | true=>bs5_0037 | false=>bs5_0038)⟩,(fun | true=>bs5_0047 | false=>bs5_0048)⟩⟩
theorem check180 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 4 3) 9 1) 3 4) (upperCut (upperCut (fun _ => tri 7) 0 5) 0 4) tree180 = true :=
  by decide +kernel

def tree181 : Cover := (.fork 1 4 (.fork 6 1 (.four [5,3,2,1,1,1,1,1]) (.four [5,3,2,2,1,1,1])) (.four [5,4,2,1,1,1,1]))
theorem support181 : Supported 5 tree181 := ⟨⟨(fun | true=>bs5_0066 | false=>bs5_0067),(fun | true=>extra12 | false=>extra13)⟩,(fun | true=>extra16 | false=>extra17)⟩
theorem check181 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 4 3) 9 1) 3 4) 0 5) (upperCut (fun _ => tri 7) 0 5) tree181 = true :=
  by decide +kernel

def tree183 : Cover := (.fork 3 3 (.fork 5 2 (.fork 9 0 (.four [6,3,2,2,2]) (.four [4,2,2,2,1,1,1,1,1])) (.four [4,3,3,2,1,1,1])) (.fork 6 1 (.four [6,4,1,1,1,1,1]) (.four [5,3,3,2,1,1])))
theorem support183 : Supported 5 tree183 := ⟨⟨⟨(fun | true=>bs5_0119 | false=>bs5_0120),(fun | true=>bs5_0033 | false=>bs5_0034)⟩,(fun | true=>extra18 | false=>extra19)⟩,⟨(fun | true=>bs5_0126 | false=>bs5_0127),(fun | true=>bs5_0072 | false=>bs5_0073)⟩⟩
theorem check183 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 4 3) 0 6) (upperCut (fun _ => tri 7) 0 6) tree183 = true :=
  by decide +kernel

def tree184 : Cover := (.four [4,3,3,2,1,1,1])
theorem support184 : Supported 5 tree184 := (fun | true=>extra18 | false=>extra19)
theorem check184 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 4 3) 0 6) 0 7) (fun _ => tri 7) tree184 = true :=
  by decide +kernel

end
end KiwiLean.S0047.BaseCert.Seven
