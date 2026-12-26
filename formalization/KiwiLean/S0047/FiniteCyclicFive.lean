import KiwiLean.S0047.BaseSigned3_000
import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.FiniteCyclicGuard

namespace KiwiLean.S0047.BaseCert.Five
noncomputable section
open OAI.Saxl Cut
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def exceptions : List (List ℕ) := [
  [3,3,3,3,1,1,1],
  [3,3,3,2,2,1,1],
  [3,3,3,3,2,1],
  [3,3,3,3,3],
  [3,2,2,2,2,2,2],
  [3,3,2,2,2,2,1],
  [3,3,3,2,2,2],
  [4,2,2,2,2,2,1],
  [4,3,2,2,2,2],
  [5,2,2,2,2,2],
  [3,3,3,1,1,1,1,1,1],
  [2,2,2,2,2,2,1,1,1],
  [2,2,2,2,2,2,2,1],
  [3,2,2,2,2,2,1,1],
  [3,3,2,2,2,1,1,1],
  [3,3,3,2,1,1,1,1],
  [4,2,2,2,2,1,1,1],
  [5,2,2,2,1,1,1,1],
  [4,4,1,1,1,1,1,1,1],
  [5,4,1,1,1,1,1,1],
  [4,3,2,2,1,1,1,1],
  [4,3,3,1,1,1,1,1],
  [4,4,2,1,1,1,1,1]]


end
end KiwiLean.S0047.BaseCert.Five
namespace KiwiLean.S0047.BaseCert.Five
noncomputable section
open OAI.Saxl Cut
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def tree4 : Cover := (.fork 3 2 (.four [4,1,1]) (.fork 1 3 (.fork 0 3 (.kernel 0 [3,3,3,3,1,1,1] []) (.four [4,1,1])) (.four [4,1,1])))
theorem support4 : Supported 3 tree4 := ⟨(fun | true=>bs3_0002 | false=>bs3_0003),⟨⟨trivial,(fun | true=>bs3_0002 | false=>bs3_0003)⟩,(fun | true=>bs3_0002 | false=>bs3_0003)⟩⟩
theorem check4 : guardTree 5 exceptions startLo (upperCut (upperCut (upperCut (upperCut (fun _ => tri 5) 0 5) 7 0) 0 4) 4 1) tree4 = true :=
  by decide +kernel

def tree7 : Cover := (.fork 3 2 (.kernel 0 [3,3,3,2,2,1,1] []) (.fork 4 2 (.kernel 0 [3,3,3,3,2,1] []) (.kernel 0 [3,3,3,3,3] [])))
theorem support7 : Supported 3 tree7 := ⟨trivial,⟨trivial,trivial⟩⟩
theorem check7 : guardTree 5 exceptions (lowerCut startLo 4 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 5) 0 5) 7 0) 0 4) 0 3) 5 1) tree7 = true :=
  by decide +kernel

def tree8 : Cover := (.fork 1 2 (.kernel 0 [3,2,2,2,2,2,2] []) (.fork 2 2 (.kernel 0 [3,3,2,2,2,2,1] []) (.kernel 0 [3,3,3,2,2,2] [])))
theorem support8 : Supported 3 tree8 := ⟨trivial,⟨trivial,trivial⟩⟩
theorem check8 : guardTree 5 exceptions (lowerCut (lowerCut startLo 4 2) 5 2) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 5) 0 5) 7 0) 0 4) 0 3) tree8 = true :=
  by decide +kernel

def tree9 : Cover := (.fork 2 2 (.fork 5 1 (.four [4,1,1]) (.fork 1 2 (.kernel 0 [4,2,2,2,2,2,1] []) (.kernel 0 [4,3,2,2,2,2] []))) (.four [4,1,1]))
theorem support9 : Supported 3 tree9 := ⟨⟨(fun | true=>bs3_0002 | false=>bs3_0003),⟨trivial,trivial⟩⟩,(fun | true=>bs3_0002 | false=>bs3_0003)⟩
theorem check9 : guardTree 5 exceptions (lowerCut (lowerCut startLo 4 2) 0 4) (upperCut (upperCut (upperCut (fun _ => tri 5) 0 5) 7 0) 0 4) tree9 = true :=
  by decide +kernel

def tree11 : Cover := (.four [4,1,1])
theorem support11 : Supported 3 tree11 := (fun | true=>bs3_0002 | false=>bs3_0003)
theorem check11 : guardTree 5 exceptions (lowerCut startLo 0 5) (upperCut (upperCut (upperCut (fun _ => tri 5) 0 5) 7 0) 5 0) tree11 = true :=
  by decide +kernel

def tree12 : Cover := (.fork 1 3 (.fork 4 1 (.four [4,1,1]) (.fork 1 2 (.fork 5 1 (.four [4,1,1]) (.kernel 0 [5,2,2,2,2,2] [])) (.four [4,1,1]))) (.four [4,1,1]))
theorem support12 : Supported 3 tree12 := ⟨⟨(fun | true=>bs3_0002 | false=>bs3_0003),⟨⟨(fun | true=>bs3_0002 | false=>bs3_0003),trivial⟩,(fun | true=>bs3_0002 | false=>bs3_0003)⟩⟩,(fun | true=>bs3_0002 | false=>bs3_0003)⟩
theorem check12 : guardTree 5 exceptions (lowerCut (lowerCut startLo 0 5) 5 1) (upperCut (upperCut (fun _ => tri 5) 0 5) 7 0) tree12 = true :=
  by decide +kernel

def tree15 : Cover := (.fork 2 1 (.kernel 2 [2,1,1,1,1,1,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1,1,1,1,1]) (.fork 1 2 (.kernel 2 [2,2,2,1,1,1,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1]) (.fork 2 2 (.kernel 2 [3,3,2,1,1,1,1,1,1,1] [3,3,2,1,1,1,1,1,1,1]) (.kernel 0 [3,3,3,1,1,1,1,1,1] []))))
theorem support15 : Supported 3 tree15 := ⟨trivial,⟨trivial,⟨trivial,trivial⟩⟩⟩
theorem check15 : guardTree 5 exceptions (lowerCut startLo 7 1) (upperCut (upperCut (upperCut (fun _ => tri 5) 0 5) 0 3) 3 1) tree15 = true :=
  by decide +kernel

def tree17 : Cover := (.fork 5 1 (.kernel 2 [2,2,2,2,1,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1]) (.fork 6 1 (.kernel 0 [2,2,2,2,2,2,1,1,1] []) (.kernel 0 [2,2,2,2,2,2,2,1] [])))
theorem support17 : Supported 3 tree17 := ⟨trivial,⟨trivial,trivial⟩⟩
theorem check17 : guardTree 5 exceptions (lowerCut (lowerCut startLo 7 1) 3 2) (upperCut (upperCut (upperCut (fun _ => tri 5) 0 5) 0 3) 0 2) tree17 = true :=
  by decide +kernel

def tree19 : Cover := (.fork 4 1 (.kernel 2 [3,2,2,2,1,1,1,1,1,1] [3,2,2,2,1,1,1,1,1,1]) (.fork 5 1 (.kernel 2 [3,2,2,2,2,1,1,1,1] [3,2,2,2,2,1,1,1,1]) (.kernel 0 [3,2,2,2,2,2,1,1] [])))
theorem support19 : Supported 3 tree19 := ⟨trivial,⟨trivial,trivial⟩⟩
theorem check19 : guardTree 5 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 3 2) 0 3) (upperCut (upperCut (upperCut (fun _ => tri 5) 0 5) 0 3) 1 2) tree19 = true :=
  by decide +kernel

def tree20 : Cover := (.fork 2 2 (.fork 4 1 (.kernel 2 [3,3,2,2,1,1,1,1,1] [3,3,2,2,1,1,1,1,1]) (.kernel 0 [3,3,2,2,2,1,1,1] [])) (.kernel 0 [3,3,3,2,1,1,1,1] []))
theorem support20 : Supported 3 tree20 := ⟨⟨trivial,trivial⟩,trivial⟩
theorem check20 : guardTree 5 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 3 2) 0 3) 1 3) (upperCut (upperCut (fun _ => tri 5) 0 5) 0 3) tree20 = true :=
  by decide +kernel

def tree23 : Cover := (.fork 2 1 (.kernel 2 [4,1,1,1,1,1,1,1,1,1,1] [4,2,1,1,1,1,1,1,1,1,1,1]) (.fork 3 1 (.kernel 2 [4,2,2,1,1,1,1,1,1,1] [4,2,2,1,1,1,1,1,1,1]) (.fork 4 1 (.kernel 2 [4,2,2,2,1,1,1,1,1] [4,2,2,2,1,1,1,1,1]) (.kernel 0 [4,2,2,2,2,1,1,1] []))))
theorem support23 : Supported 3 tree23 := ⟨trivial,⟨trivial,⟨trivial,trivial⟩⟩⟩
theorem check23 : guardTree 5 exceptions (lowerCut (lowerCut startLo 7 1) 0 4) (upperCut (upperCut (upperCut (fun _ => tri 5) 0 5) 1 2) 0 4) tree23 = true :=
  by decide +kernel

def tree24 : Cover := (.fork 2 1 (.fork 1 1 .critical (.one [2,1,1,1,1,1,1,1,1])) (.fork 3 1 (.one [2,2,1,1,1,1,1,1]) (.kernel 0 [5,2,2,2,1,1,1,1] [])))
theorem support24 : Supported 3 tree24 := ⟨⟨trivial,(fun | true=>bs4_0001 | false=>bs4_0002)⟩,⟨(fun | true=>bs4_0003 | false=>bs4_0004),trivial⟩⟩
theorem check24 : guardTree 5 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 0 4) 0 5) (upperCut (upperCut (fun _ => tri 5) 0 5) 1 2) tree24 = true :=
  by decide +kernel

def tree26 : Cover := (.fork 0 4 (.fork 1 3 (.kernel 2 [4,3,1,1,1,1,1,1,1,1] [4,3,1,1,1,1,1,1,1,1]) (.kernel 0 [4,4,1,1,1,1,1,1,1] [])) (.fork 1 3 (.one [3,1,1,1,1,1,1,1]) (.kernel 0 [5,4,1,1,1,1,1,1] [])))
theorem support26 : Supported 3 tree26 := ⟨⟨trivial,trivial⟩,⟨(fun | true=>bs4_0005 | false=>bs4_0006),trivial⟩⟩
theorem check26 : guardTree 5 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 0 4) 1 3) (upperCut (upperCut (fun _ => tri 5) 0 5) 2 1) tree26 = true :=
  by decide +kernel

def tree27 : Cover := (.fork 0 4 (.fork 1 3 (.fork 2 2 (.fork 3 1 (.kernel 2 [4,3,2,1,1,1,1,1,1] [4,3,2,1,1,1,1,1,1]) (.kernel 0 [4,3,2,2,1,1,1,1] [])) (.kernel 0 [4,3,3,1,1,1,1,1] [])) (.kernel 0 [4,4,2,1,1,1,1,1] [])) (.one [3,2,1,1,1,1,1]))
theorem support27 : Supported 3 tree27 := ⟨⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial⟩,(fun | true=>bs4_0007 | false=>bs4_0008)⟩
theorem check27 : guardTree 5 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 4) 1 3) 2 2) (upperCut (fun _ => tri 5) 0 5) tree27 = true :=
  by decide +kernel

def tree29 : Cover := (.four [4,1,1])
theorem support29 : Supported 3 tree29 := (fun | true=>bs3_0002 | false=>bs3_0003)
theorem check29 : guardTree 5 exceptions (lowerCut startLo 0 6) (upperCut (fun _ => tri 5) 4 0) tree29 = true :=
  by decide +kernel

def tree32 : Cover := (.fork 0 6 (.fork 1 3 (.fork 1 1 (.one [2,1,1,1,1,1,1,1,1]) (.one [3,1,1,1,1,1,1,1])) (.four [4,1,1])) (.fork 1 2 (.one [3,1,1,1,1,1,1,1]) (.four [4,1,1])))
theorem support32 : Supported 3 tree32 := ⟨⟨⟨(fun | true=>bs4_0001 | false=>bs4_0002),(fun | true=>bs4_0005 | false=>bs4_0006)⟩,(fun | true=>bs3_0002 | false=>bs3_0003)⟩,⟨(fun | true=>bs4_0005 | false=>bs4_0006),(fun | true=>bs3_0002 | false=>bs3_0003)⟩⟩
theorem check32 : guardTree 5 exceptions (lowerCut (lowerCut startLo 0 6) 4 1) (upperCut (upperCut (fun _ => tri 5) 2 1) 0 7) tree32 = true :=
  by decide +kernel

def tree33 : Cover := (.fork 0 8 (.fork 1 2 (.fork 1 1 (.one [3,1,1,1,1,1,1,1]) (.four [4,1,1])) (.four [4,1,1])) (.four [4,1,1]))
theorem support33 : Supported 3 tree33 := ⟨⟨⟨(fun | true=>bs4_0005 | false=>bs4_0006),(fun | true=>bs3_0002 | false=>bs3_0003)⟩,(fun | true=>bs3_0002 | false=>bs3_0003)⟩,(fun | true=>bs3_0002 | false=>bs3_0003)⟩
theorem check33 : guardTree 5 exceptions (lowerCut (lowerCut (lowerCut startLo 0 6) 4 1) 0 8) (upperCut (fun _ => tri 5) 2 1) tree33 = true :=
  by decide +kernel

def tree34 : Cover := (.fork 0 6 (.fork 3 1 (.fork 1 3 (.fork 1 2 (.one [3,2,1,1,1,1,1]) (.four [4,1,1])) (.four [4,1,1])) (.four [4,1,1])) (.four [4,1,1]))
theorem support34 : Supported 3 tree34 := ⟨⟨⟨⟨(fun | true=>bs4_0007 | false=>bs4_0008),(fun | true=>bs3_0002 | false=>bs3_0003)⟩,(fun | true=>bs3_0002 | false=>bs3_0003)⟩,(fun | true=>bs3_0002 | false=>bs3_0003)⟩,(fun | true=>bs3_0002 | false=>bs3_0003)⟩
theorem check34 : guardTree 5 exceptions (lowerCut (lowerCut (lowerCut startLo 0 6) 4 1) 2 2) (fun _ => tri 5) tree34 = true :=
  by decide +kernel

end
end KiwiLean.S0047.BaseCert.Five
namespace KiwiLean.S0047.BaseCert.Five
noncomputable section
open OAI.Saxl Cut
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def tree6 : Cover := .fork 5 1 tree7 tree8
theorem support6 : Supported 3 tree6 := ⟨support7,support8⟩
theorem check6 : guardTree 5 exceptions (lowerCut startLo 4 2) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 5) 0 5) 7 0) 0 4) 0 3) tree6 = true :=
  Bool.and_eq_true_iff.mpr ⟨check7,check8⟩

def tree5 : Cover := .fork 0 3 tree6 tree9
theorem support5 : Supported 3 tree5 := ⟨support6,support9⟩
theorem check5 : guardTree 5 exceptions (lowerCut startLo 4 2) (upperCut (upperCut (upperCut (fun _ => tri 5) 0 5) 7 0) 0 4) tree5 = true :=
  Bool.and_eq_true_iff.mpr ⟨check6,check9⟩

def tree3 : Cover := .fork 4 1 tree4 tree5
theorem support3 : Supported 3 tree3 := ⟨support4,support5⟩
theorem check3 : guardTree 5 exceptions startLo (upperCut (upperCut (upperCut (fun _ => tri 5) 0 5) 7 0) 0 4) tree3 = true :=
  Bool.and_eq_true_iff.mpr ⟨check4,check5⟩

def tree10 : Cover := .fork 5 0 tree11 tree12
theorem support10 : Supported 3 tree10 := ⟨support11,support12⟩
theorem check10 : guardTree 5 exceptions (lowerCut startLo 0 5) (upperCut (upperCut (fun _ => tri 5) 0 5) 7 0) tree10 = true :=
  Bool.and_eq_true_iff.mpr ⟨check11,check12⟩

def tree2 : Cover := .fork 0 4 tree3 tree10
theorem support2 : Supported 3 tree2 := ⟨support3,support10⟩
theorem check2 : guardTree 5 exceptions startLo (upperCut (upperCut (fun _ => tri 5) 0 5) 7 0) tree2 = true :=
  Bool.and_eq_true_iff.mpr ⟨check3,check10⟩

def tree18 : Cover := .fork 1 2 tree19 tree20
theorem support18 : Supported 3 tree18 := ⟨support19,support20⟩
theorem check18 : guardTree 5 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 3 2) 0 3) (upperCut (upperCut (fun _ => tri 5) 0 5) 0 3) tree18 = true :=
  Bool.and_eq_true_iff.mpr ⟨check19,check20⟩

def tree16 : Cover := .fork 0 2 tree17 tree18
theorem support16 : Supported 3 tree16 := ⟨support17,support18⟩
theorem check16 : guardTree 5 exceptions (lowerCut (lowerCut startLo 7 1) 3 2) (upperCut (upperCut (fun _ => tri 5) 0 5) 0 3) tree16 = true :=
  Bool.and_eq_true_iff.mpr ⟨check17,check18⟩

def tree14 : Cover := .fork 3 1 tree15 tree16
theorem support14 : Supported 3 tree14 := ⟨support15,support16⟩
theorem check14 : guardTree 5 exceptions (lowerCut startLo 7 1) (upperCut (upperCut (fun _ => tri 5) 0 5) 0 3) tree14 = true :=
  Bool.and_eq_true_iff.mpr ⟨check15,check16⟩

def tree22 : Cover := .fork 0 4 tree23 tree24
theorem support22 : Supported 3 tree22 := ⟨support23,support24⟩
theorem check22 : guardTree 5 exceptions (lowerCut (lowerCut startLo 7 1) 0 4) (upperCut (upperCut (fun _ => tri 5) 0 5) 1 2) tree22 = true :=
  Bool.and_eq_true_iff.mpr ⟨check23,check24⟩

def tree25 : Cover := .fork 2 1 tree26 tree27
theorem support25 : Supported 3 tree25 := ⟨support26,support27⟩
theorem check25 : guardTree 5 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 0 4) 1 3) (upperCut (fun _ => tri 5) 0 5) tree25 = true :=
  Bool.and_eq_true_iff.mpr ⟨check26,check27⟩

def tree21 : Cover := .fork 1 2 tree22 tree25
theorem support21 : Supported 3 tree21 := ⟨support22,support25⟩
theorem check21 : guardTree 5 exceptions (lowerCut (lowerCut startLo 7 1) 0 4) (upperCut (fun _ => tri 5) 0 5) tree21 = true :=
  Bool.and_eq_true_iff.mpr ⟨check22,check25⟩

def tree13 : Cover := .fork 0 3 tree14 tree21
theorem support13 : Supported 3 tree13 := ⟨support14,support21⟩
theorem check13 : guardTree 5 exceptions (lowerCut startLo 7 1) (upperCut (fun _ => tri 5) 0 5) tree13 = true :=
  Bool.and_eq_true_iff.mpr ⟨check14,check21⟩

def tree1 : Cover := .fork 7 0 tree2 tree13
theorem support1 : Supported 3 tree1 := ⟨support2,support13⟩
theorem check1 : guardTree 5 exceptions startLo (upperCut (fun _ => tri 5) 0 5) tree1 = true :=
  Bool.and_eq_true_iff.mpr ⟨check2,check13⟩

def tree31 : Cover := .fork 0 7 tree32 tree33
theorem support31 : Supported 3 tree31 := ⟨support32,support33⟩
theorem check31 : guardTree 5 exceptions (lowerCut (lowerCut startLo 0 6) 4 1) (upperCut (fun _ => tri 5) 2 1) tree31 = true :=
  Bool.and_eq_true_iff.mpr ⟨check32,check33⟩

def tree30 : Cover := .fork 2 1 tree31 tree34
theorem support30 : Supported 3 tree30 := ⟨support31,support34⟩
theorem check30 : guardTree 5 exceptions (lowerCut (lowerCut startLo 0 6) 4 1) (fun _ => tri 5) tree30 = true :=
  Bool.and_eq_true_iff.mpr ⟨check31,check34⟩

def tree28 : Cover := .fork 4 0 tree29 tree30
theorem support28 : Supported 3 tree28 := ⟨support29,support30⟩
theorem check28 : guardTree 5 exceptions (lowerCut startLo 0 6) (fun _ => tri 5) tree28 = true :=
  Bool.and_eq_true_iff.mpr ⟨check29,check30⟩

def tree0 : Cover := .fork 0 5 tree1 tree28
theorem support0 : Supported 3 tree0 := ⟨support1,support28⟩
theorem check0 : guardTree 5 exceptions startLo (fun _ => tri 5) tree0 = true :=
  Bool.and_eq_true_iff.mpr ⟨check1,check28⟩


theorem guarded {μ : YoungDiagram} (reg : RegularCyclicShape 5 μ)
    (out : μ.rowLens ∉ exceptions) (a : Tableau (staircase 5).card μ) :
    ∀ p,HasSignedCyclic a p :=
  guarded_level (h:=3) (by decide) exceptions tree0 support0 check0 reg out a

#print axioms guarded
end
end KiwiLean.S0047.BaseCert.Five
