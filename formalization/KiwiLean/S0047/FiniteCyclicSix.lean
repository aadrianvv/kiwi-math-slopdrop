import KiwiLean.S0047.FiniteCyclicSixPart0
import KiwiLean.S0047.FiniteCyclicSixPart1

namespace KiwiLean.S0047.BaseCert.Six
noncomputable section
open OAI.Saxl Cut
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def tree6 : Cover := .fork 6 1 tree7 tree8
theorem support6 : Supported 4 tree6 := ⟨support7,support8⟩
theorem check6 : guardTree 6 exceptions startLo (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 3 2) 2 3) 0 7) 1 5) tree6 = true :=
  Bool.and_eq_true_iff.mpr ⟨check7,check8⟩

def tree5 : Cover := .fork 1 5 tree6 tree9
theorem support5 : Supported 4 tree5 := ⟨support6,support9⟩
theorem check5 : guardTree 6 exceptions startLo (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 3 2) 2 3) 0 7) tree5 = true :=
  Bool.and_eq_true_iff.mpr ⟨check6,check9⟩

def tree4 : Cover := .fork 0 7 tree5 tree10
theorem support4 : Supported 4 tree4 := ⟨support5,support10⟩
theorem check4 : guardTree 6 exceptions startLo (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 3 2) 2 3) tree4 = true :=
  Bool.and_eq_true_iff.mpr ⟨check5,check10⟩

def tree11 : Cover := .fork 2 4 tree12 tree13
theorem support11 : Supported 4 tree11 := ⟨support12,support13⟩
theorem check11 : guardTree 6 exceptions (lowerCut startLo 2 4) (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 3 2) tree11 = true :=
  Bool.and_eq_true_iff.mpr ⟨check12,check13⟩

def tree3 : Cover := .fork 2 3 tree4 tree11
theorem support3 : Supported 4 tree3 := ⟨support4,support11⟩
theorem check3 : guardTree 6 exceptions startLo (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 3 2) tree3 = true :=
  Bool.and_eq_true_iff.mpr ⟨check4,check11⟩

def tree18 : Cover := .fork 0 5 tree19 tree20
theorem support18 : Supported 4 tree18 := ⟨support19,support20⟩
theorem check18 : guardTree 6 exceptions (lowerCut startLo 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 1 4) 2 3) 1 3) 0 6) tree18 = true :=
  Bool.and_eq_true_iff.mpr ⟨check19,check20⟩

def tree17 : Cover := .fork 0 6 tree18 tree21
theorem support17 : Supported 4 tree17 := ⟨support18,support21⟩
theorem check17 : guardTree 6 exceptions (lowerCut startLo 3 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 1 4) 2 3) 1 3) tree17 = true :=
  Bool.and_eq_true_iff.mpr ⟨check18,check21⟩

def tree22 : Cover := .fork 0 6 tree23 tree24
theorem support22 : Supported 4 tree22 := ⟨support23,support24⟩
theorem check22 : guardTree 6 exceptions (lowerCut (lowerCut startLo 3 3) 1 4) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 1 4) 2 3) tree22 = true :=
  Bool.and_eq_true_iff.mpr ⟨check23,check24⟩

def tree16 : Cover := .fork 1 3 tree17 tree22
theorem support16 : Supported 4 tree16 := ⟨support17,support22⟩
theorem check16 : guardTree 6 exceptions (lowerCut startLo 3 3) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 1 4) 2 3) tree16 = true :=
  Bool.and_eq_true_iff.mpr ⟨check17,check22⟩

def tree15 : Cover := .fork 2 3 tree16 tree25
theorem support15 : Supported 4 tree15 := ⟨support16,support25⟩
theorem check15 : guardTree 6 exceptions (lowerCut startLo 3 3) (upperCut (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) 1 4) tree15 = true :=
  Bool.and_eq_true_iff.mpr ⟨check16,check25⟩

def tree14 : Cover := .fork 1 4 tree15 tree26
theorem support14 : Supported 4 tree14 := ⟨support15,support26⟩
theorem check14 : guardTree 6 exceptions (lowerCut startLo 3 3) (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) tree14 = true :=
  Bool.and_eq_true_iff.mpr ⟨check15,check26⟩

def tree2 : Cover := .fork 3 2 tree3 tree14
theorem support2 : Supported 4 tree2 := ⟨support3,support14⟩
theorem check2 : guardTree 6 exceptions startLo (upperCut (upperCut (fun _ => tri 6) 7 0) 0 8) tree2 = true :=
  Bool.and_eq_true_iff.mpr ⟨check3,check14⟩

def tree30 : Cover := .fork 0 10 tree31 tree32
theorem support30 : Supported 4 tree30 := ⟨support31,support32⟩
theorem check30 : guardTree 6 exceptions (lowerCut (lowerCut startLo 0 9) 5 1) (upperCut (upperCut (fun _ => tri 6) 7 0) 1 4) tree30 = true :=
  Bool.and_eq_true_iff.mpr ⟨check31,check32⟩

def tree28 : Cover := .fork 5 0 tree29 tree30
theorem support28 : Supported 4 tree28 := ⟨support29,support30⟩
theorem check28 : guardTree 6 exceptions (lowerCut startLo 0 9) (upperCut (upperCut (fun _ => tri 6) 7 0) 1 4) tree28 = true :=
  Bool.and_eq_true_iff.mpr ⟨check29,check30⟩

def tree27 : Cover := .fork 1 4 tree28 tree33
theorem support27 : Supported 4 tree27 := ⟨support28,support33⟩
theorem check27 : guardTree 6 exceptions (lowerCut startLo 0 9) (upperCut (fun _ => tri 6) 7 0) tree27 = true :=
  Bool.and_eq_true_iff.mpr ⟨check28,check33⟩

def tree1 : Cover := .fork 0 8 tree2 tree27
theorem support1 : Supported 4 tree1 := ⟨support2,support27⟩
theorem check1 : guardTree 6 exceptions startLo (upperCut (fun _ => tri 6) 7 0) tree1 = true :=
  Bool.and_eq_true_iff.mpr ⟨check2,check27⟩

def tree39 : Cover := .fork 4 2 tree40 tree41
theorem support39 : Supported 4 tree39 := ⟨support40,support41⟩
theorem check39 : guardTree 6 exceptions (lowerCut startLo 7 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) 0 4) 1 3) 0 3) tree39 = true :=
  Bool.and_eq_true_iff.mpr ⟨check40,check41⟩

def tree38 : Cover := .fork 0 3 tree39 tree42
theorem support38 : Supported 4 tree38 := ⟨support39,support42⟩
theorem check38 : guardTree 6 exceptions (lowerCut startLo 7 1) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) 0 4) 1 3) tree38 = true :=
  Bool.and_eq_true_iff.mpr ⟨check39,check42⟩

def tree44 : Cover := .fork 3 2 tree45 tree46
theorem support44 : Supported 4 tree44 := ⟨support45,support46⟩
theorem check44 : guardTree 6 exceptions (lowerCut (lowerCut startLo 7 1) 1 4) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) 0 4) 2 3) tree44 = true :=
  Bool.and_eq_true_iff.mpr ⟨check45,check46⟩

def tree43 : Cover := .fork 2 3 tree44 tree47
theorem support43 : Supported 4 tree43 := ⟨support44,support47⟩
theorem check43 : guardTree 6 exceptions (lowerCut (lowerCut startLo 7 1) 1 4) (upperCut (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) 0 4) tree43 = true :=
  Bool.and_eq_true_iff.mpr ⟨check44,check47⟩

def tree37 : Cover := .fork 1 3 tree38 tree43
theorem support37 : Supported 4 tree37 := ⟨support38,support43⟩
theorem check37 : guardTree 6 exceptions (lowerCut startLo 7 1) (upperCut (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) 0 4) tree37 = true :=
  Bool.and_eq_true_iff.mpr ⟨check38,check43⟩

def tree52 : Cover := .fork 2 2 tree53 tree54
theorem support52 : Supported 4 tree52 := ⟨support53,support54⟩
theorem check52 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 5) 5 2) 1 4) (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) tree52 = true :=
  Bool.and_eq_true_iff.mpr ⟨check53,check54⟩

def tree50 : Cover := .fork 1 3 tree51 tree52
theorem support50 : Supported 4 tree50 := ⟨support51,support52⟩
theorem check50 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 0 5) 5 2) (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) tree50 = true :=
  Bool.and_eq_true_iff.mpr ⟨check51,check52⟩

def tree48 : Cover := .fork 5 1 tree49 tree50
theorem support48 : Supported 4 tree48 := ⟨support49,support50⟩
theorem check48 : guardTree 6 exceptions (lowerCut (lowerCut startLo 7 1) 0 5) (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) tree48 = true :=
  Bool.and_eq_true_iff.mpr ⟨check49,check50⟩

def tree36 : Cover := .fork 0 4 tree37 tree48
theorem support36 : Supported 4 tree36 := ⟨support37,support48⟩
theorem check36 : guardTree 6 exceptions (lowerCut startLo 7 1) (upperCut (upperCut (fun _ => tri 6) 0 5) 10 0) tree36 = true :=
  Bool.and_eq_true_iff.mpr ⟨check37,check48⟩

def tree56 : Cover := .fork 14 0 tree57 tree58
theorem support56 : Supported 4 tree56 := ⟨support57,support58⟩
theorem check56 : guardTree 6 exceptions (lowerCut (lowerCut startLo 7 1) 10 1) (upperCut (upperCut (fun _ => tri 6) 0 5) 4 1) tree56 = true :=
  Bool.and_eq_true_iff.mpr ⟨check57,check58⟩

def tree60 : Cover := .fork 1 2 tree61 tree62
theorem support60 : Supported 4 tree60 := ⟨support61,support62⟩
theorem check60 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 10 1) 4 2) (upperCut (upperCut (fun _ => tri 6) 0 5) 0 3) tree60 = true :=
  Bool.and_eq_true_iff.mpr ⟨check61,check62⟩

def tree59 : Cover := .fork 0 3 tree60 tree63
theorem support59 : Supported 4 tree59 := ⟨support60,support63⟩
theorem check59 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 10 1) 4 2) (upperCut (fun _ => tri 6) 0 5) tree59 = true :=
  Bool.and_eq_true_iff.mpr ⟨check60,check63⟩

def tree55 : Cover := .fork 4 1 tree56 tree59
theorem support55 : Supported 4 tree55 := ⟨support56,support59⟩
theorem check55 : guardTree 6 exceptions (lowerCut (lowerCut startLo 7 1) 10 1) (upperCut (fun _ => tri 6) 0 5) tree55 = true :=
  Bool.and_eq_true_iff.mpr ⟨check56,check59⟩

def tree35 : Cover := .fork 10 0 tree36 tree55
theorem support35 : Supported 4 tree35 := ⟨support36,support55⟩
theorem check35 : guardTree 6 exceptions (lowerCut startLo 7 1) (upperCut (fun _ => tri 6) 0 5) tree35 = true :=
  Bool.and_eq_true_iff.mpr ⟨check36,check55⟩

def tree68 : Cover := .fork 0 6 tree69 tree70
theorem support68 : Supported 4 tree68 := ⟨support69,support70⟩
theorem check68 : guardTree 6 exceptions (lowerCut (lowerCut startLo 7 1) 0 6) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 6) 3 1) 1 3) 0 8) 1 2) tree68 = true :=
  Bool.and_eq_true_iff.mpr ⟨check69,check70⟩

def tree67 : Cover := .fork 1 2 tree68 tree71
theorem support67 : Supported 4 tree67 := ⟨support68,support71⟩
theorem check67 : guardTree 6 exceptions (lowerCut (lowerCut startLo 7 1) 0 6) (upperCut (upperCut (upperCut (fun _ => tri 6) 3 1) 1 3) 0 8) tree67 = true :=
  Bool.and_eq_true_iff.mpr ⟨check68,check71⟩

def tree66 : Cover := .fork 0 8 tree67 tree72
theorem support66 : Supported 4 tree66 := ⟨support67,support72⟩
theorem check66 : guardTree 6 exceptions (lowerCut (lowerCut startLo 7 1) 0 6) (upperCut (upperCut (fun _ => tri 6) 3 1) 1 3) tree66 = true :=
  Bool.and_eq_true_iff.mpr ⟨check67,check72⟩

def tree65 : Cover := .fork 1 3 tree66 tree73
theorem support65 : Supported 4 tree65 := ⟨support66,support73⟩
theorem check65 : guardTree 6 exceptions (lowerCut (lowerCut startLo 7 1) 0 6) (upperCut (fun _ => tri 6) 3 1) tree65 = true :=
  Bool.and_eq_true_iff.mpr ⟨check66,check73⟩

def tree77 : Cover := .fork 1 2 tree78 tree79
theorem support77 : Supported 4 tree77 := ⟨support78,support79⟩
theorem check77 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) (upperCut (upperCut (upperCut (fun _ => tri 6) 0 6) 2 2) 1 3) tree77 = true :=
  Bool.and_eq_true_iff.mpr ⟨check78,check79⟩

def tree76 : Cover := .fork 1 3 tree77 tree80
theorem support76 : Supported 4 tree76 := ⟨support77,support80⟩
theorem check76 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) (upperCut (upperCut (fun _ => tri 6) 0 6) 2 2) tree76 = true :=
  Bool.and_eq_true_iff.mpr ⟨check77,check80⟩

def tree81 : Cover := .fork 4 1 tree82 tree83
theorem support81 : Supported 4 tree81 := ⟨support82,support83⟩
theorem check81 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) 2 3) (upperCut (fun _ => tri 6) 0 6) tree81 = true :=
  Bool.and_eq_true_iff.mpr ⟨check82,check83⟩

def tree75 : Cover := .fork 2 2 tree76 tree81
theorem support75 : Supported 4 tree75 := ⟨support76,support81⟩
theorem check75 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) (upperCut (fun _ => tri 6) 0 6) tree75 = true :=
  Bool.and_eq_true_iff.mpr ⟨check76,check81⟩

def tree88 : Cover := .fork 1 2 tree89 tree90
theorem support88 : Supported 4 tree88 := ⟨support89,support90⟩
theorem check88 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) 0 7) 5 2) (upperCut (upperCut (fun _ => tri 6) 0 7) 1 3) tree88 = true :=
  Bool.and_eq_true_iff.mpr ⟨check89,check90⟩

def tree86 : Cover := .fork 5 1 tree87 tree88
theorem support86 : Supported 4 tree86 := ⟨support87,support88⟩
theorem check86 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) 0 7) (upperCut (upperCut (fun _ => tri 6) 0 7) 1 3) tree86 = true :=
  Bool.and_eq_true_iff.mpr ⟨check87,check88⟩

def tree85 : Cover := .fork 1 3 tree86 tree91
theorem support85 : Supported 4 tree85 := ⟨support86,support91⟩
theorem check85 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) 0 7) (upperCut (fun _ => tri 6) 0 7) tree85 = true :=
  Bool.and_eq_true_iff.mpr ⟨check86,check91⟩

def tree92 : Cover := .fork 0 8 tree93 tree94
theorem support92 : Supported 4 tree92 := ⟨support93,support94⟩
theorem check92 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) 0 7) 0 8) (fun _ => tri 6) tree92 = true :=
  Bool.and_eq_true_iff.mpr ⟨check93,check94⟩

def tree84 : Cover := .fork 0 7 tree85 tree92
theorem support84 : Supported 4 tree84 := ⟨support85,support92⟩
theorem check84 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) 0 7) (fun _ => tri 6) tree84 = true :=
  Bool.and_eq_true_iff.mpr ⟨check85,check92⟩

def tree74 : Cover := .fork 0 6 tree75 tree84
theorem support74 : Supported 4 tree74 := ⟨support75,support84⟩
theorem check74 : guardTree 6 exceptions (lowerCut (lowerCut (lowerCut startLo 7 1) 0 6) 3 2) (fun _ => tri 6) tree74 = true :=
  Bool.and_eq_true_iff.mpr ⟨check75,check84⟩

def tree64 : Cover := .fork 3 1 tree65 tree74
theorem support64 : Supported 4 tree64 := ⟨support65,support74⟩
theorem check64 : guardTree 6 exceptions (lowerCut (lowerCut startLo 7 1) 0 6) (fun _ => tri 6) tree64 = true :=
  Bool.and_eq_true_iff.mpr ⟨check65,check74⟩

def tree34 : Cover := .fork 0 5 tree35 tree64
theorem support34 : Supported 4 tree34 := ⟨support35,support64⟩
theorem check34 : guardTree 6 exceptions (lowerCut startLo 7 1) (fun _ => tri 6) tree34 = true :=
  Bool.and_eq_true_iff.mpr ⟨check35,check64⟩

def tree0 : Cover := .fork 7 0 tree1 tree34
theorem support0 : Supported 4 tree0 := ⟨support1,support34⟩
theorem check0 : guardTree 6 exceptions startLo (fun _ => tri 6) tree0 = true :=
  Bool.and_eq_true_iff.mpr ⟨check1,check34⟩


theorem guarded {μ : YoungDiagram} (reg : RegularCyclicShape 6 μ)
    (out : μ.rowLens ∉ exceptions) (a : Tableau (staircase 6).card μ) :
    ∀ p,HasSignedCyclic a p :=
  guarded_level (h:=4) (by decide) exceptions tree0 support0 check0 reg out a

#print axioms guarded
end
end KiwiLean.S0047.BaseCert.Six
