import KiwiLean.S0047.FiniteCyclicSevenPart0
import KiwiLean.S0047.FiniteCyclicSevenPart1
import KiwiLean.S0047.FiniteCyclicSevenPart2

namespace KiwiLean.S0047.BaseCert.Seven
noncomputable section
open OAI.Saxl Cut
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def tree10 : Cover := .fork 3 1 tree11 tree12
theorem support10 : Supported 5 tree10 := ⟨support11,support12⟩
theorem check10 : guardTree 7 exceptions (lowerCut (lowerCut startLo 1 4) 0 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 7 1) 5 1) 2 2) tree10 = true :=
  Bool.and_eq_true_iff.mpr ⟨check11,check12⟩

def tree9 : Cover := .fork 2 2 tree10 tree13
theorem support9 : Supported 5 tree9 := ⟨support10,support13⟩
theorem check9 : guardTree 7 exceptions (lowerCut (lowerCut startLo 1 4) 0 6) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 7 1) 5 1) tree9 = true :=
  Bool.and_eq_true_iff.mpr ⟨check10,check13⟩

def tree7 : Cover := .fork 0 5 tree8 tree9
theorem support7 : Supported 5 tree7 := ⟨support8,support9⟩
theorem check7 : guardTree 7 exceptions (lowerCut startLo 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 7 1) 5 1) tree7 = true :=
  Bool.and_eq_true_iff.mpr ⟨check8,check9⟩

def tree5 : Cover := .fork 1 3 tree6 tree7
theorem support5 : Supported 5 tree5 := ⟨support6,support7⟩
theorem check5 : guardTree 7 exceptions startLo (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 7 1) 5 1) tree5 = true :=
  Bool.and_eq_true_iff.mpr ⟨check6,check7⟩

def tree15 : Cover := .fork 1 4 tree16 tree17
theorem support15 : Supported 5 tree15 := ⟨support16,support17⟩
theorem check15 : guardTree 7 exceptions (lowerCut startLo 5 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 7 1) 14 0) tree15 = true :=
  Bool.and_eq_true_iff.mpr ⟨check16,check17⟩

def tree14 : Cover := .fork 14 0 tree15 tree18
theorem support14 : Supported 5 tree14 := ⟨support15,support18⟩
theorem check14 : guardTree 7 exceptions (lowerCut startLo 5 2) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 7 1) tree14 = true :=
  Bool.and_eq_true_iff.mpr ⟨check15,check18⟩

def tree4 : Cover := .fork 5 1 tree5 tree14
theorem support4 : Supported 5 tree4 := ⟨support5,support14⟩
theorem check4 : guardTree 7 exceptions startLo (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 7 1) tree4 = true :=
  Bool.and_eq_true_iff.mpr ⟨check5,check14⟩

def tree21 : Cover := .fork 8 1 tree22 tree23
theorem support21 : Supported 5 tree21 := ⟨support22,support23⟩
theorem check21 : guardTree 7 exceptions (lowerCut startLo 7 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 3 2) 9 1) tree21 = true :=
  Bool.and_eq_true_iff.mpr ⟨check22,check23⟩

def tree26 : Cover := .fork 0 5 tree27 tree28
theorem support26 : Supported 5 tree26 := ⟨support27,support28⟩
theorem check26 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 7 2) 9 2) 0 5) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 3 2) tree26 = true :=
  Bool.and_eq_true_iff.mpr ⟨check27,check28⟩

def tree24 : Cover := .fork 0 4 tree25 tree26
theorem support24 : Supported 5 tree24 := ⟨support25,support26⟩
theorem check24 : guardTree 7 exceptions (lowerCut (lowerCut startLo 7 2) 9 2) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 3 2) tree24 = true :=
  Bool.and_eq_true_iff.mpr ⟨check25,check26⟩

def tree20 : Cover := .fork 9 1 tree21 tree24
theorem support20 : Supported 5 tree20 := ⟨support21,support24⟩
theorem check20 : guardTree 7 exceptions (lowerCut startLo 7 2) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 3 2) tree20 = true :=
  Bool.and_eq_true_iff.mpr ⟨check21,check24⟩

def tree33 : Cover := .fork 0 5 tree34 tree35
theorem support33 : Supported 5 tree33 := ⟨support34,support35⟩
theorem check33 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 7 2) 3 3) 1 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 5 2) 4 2) tree33 = true :=
  Bool.and_eq_true_iff.mpr ⟨check34,check35⟩

def tree32 : Cover := .fork 4 2 tree33 tree36
theorem support32 : Supported 5 tree32 := ⟨support33,support36⟩
theorem check32 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 7 2) 3 3) 1 4) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 5 2) tree32 = true :=
  Bool.and_eq_true_iff.mpr ⟨check33,check36⟩

def tree30 : Cover := .fork 1 3 tree31 tree32
theorem support30 : Supported 5 tree30 := ⟨support31,support32⟩
theorem check30 : guardTree 7 exceptions (lowerCut (lowerCut startLo 7 2) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 5 2) tree30 = true :=
  Bool.and_eq_true_iff.mpr ⟨check31,check32⟩

def tree40 : Cover := .fork 1 3 tree41 tree42
theorem support40 : Supported 5 tree40 := ⟨support41,support42⟩
theorem check40 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 3 3) 5 3) 0 4) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 0 4) tree40 = true :=
  Bool.and_eq_true_iff.mpr ⟨check41,check42⟩

def tree38 : Cover := .fork 0 3 tree39 tree40
theorem support38 : Supported 5 tree38 := ⟨support39,support40⟩
theorem check38 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 7 2) 3 3) 5 3) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) 0 4) tree38 = true :=
  Bool.and_eq_true_iff.mpr ⟨check39,check40⟩

def tree37 : Cover := .fork 0 4 tree38 tree43
theorem support37 : Supported 5 tree37 := ⟨support38,support43⟩
theorem check37 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 7 2) 3 3) 5 3) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) tree37 = true :=
  Bool.and_eq_true_iff.mpr ⟨check38,check43⟩

def tree29 : Cover := .fork 5 2 tree30 tree37
theorem support29 : Supported 5 tree29 := ⟨support30,support37⟩
theorem check29 : guardTree 7 exceptions (lowerCut (lowerCut startLo 7 2) 3 3) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) tree29 = true :=
  Bool.and_eq_true_iff.mpr ⟨check30,check37⟩

def tree19 : Cover := .fork 3 2 tree20 tree29
theorem support19 : Supported 5 tree19 := ⟨support20,support29⟩
theorem check19 : guardTree 7 exceptions (lowerCut startLo 7 2) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) tree19 = true :=
  Bool.and_eq_true_iff.mpr ⟨check20,check29⟩

def tree3 : Cover := .fork 7 1 tree4 tree19
theorem support3 : Supported 5 tree3 := ⟨support4,support19⟩
theorem check3 : guardTree 7 exceptions startLo (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 0 6) tree3 = true :=
  Bool.and_eq_true_iff.mpr ⟨check4,check19⟩

def tree47 : Cover := .fork 3 2 tree48 tree49
theorem support47 : Supported 5 tree47 := ⟨support48,support49⟩
theorem check47 : guardTree 7 exceptions (lowerCut startLo 0 7) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 9 0) 4 2) tree47 = true :=
  Bool.and_eq_true_iff.mpr ⟨check48,check49⟩

def tree46 : Cover := .fork 4 2 tree47 tree50
theorem support46 : Supported 5 tree46 := ⟨support47,support50⟩
theorem check46 : guardTree 7 exceptions (lowerCut startLo 0 7) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 9 0) tree46 = true :=
  Bool.and_eq_true_iff.mpr ⟨check47,check50⟩

def tree54 : Cover := .fork 0 8 tree55 tree56
theorem support54 : Supported 5 tree54 := ⟨support55,support56⟩
theorem check54 : guardTree 7 exceptions (lowerCut (lowerCut startLo 0 7) 9 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 10 0) 3 2) 2 2) tree54 = true :=
  Bool.and_eq_true_iff.mpr ⟨check55,check56⟩

def tree57 : Cover := .fork 1 5 tree58 tree59
theorem support57 : Supported 5 tree57 := ⟨support58,support59⟩
theorem check57 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 7) 9 1) 2 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 10 0) 3 2) tree57 = true :=
  Bool.and_eq_true_iff.mpr ⟨check58,check59⟩

def tree53 : Cover := .fork 2 2 tree54 tree57
theorem support53 : Supported 5 tree53 := ⟨support54,support57⟩
theorem check53 : guardTree 7 exceptions (lowerCut (lowerCut startLo 0 7) 9 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 10 0) 3 2) tree53 = true :=
  Bool.and_eq_true_iff.mpr ⟨check54,check57⟩

def tree60 : Cover := .fork 1 4 tree61 tree62
theorem support60 : Supported 5 tree60 := ⟨support61,support62⟩
theorem check60 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 7) 9 1) 3 3) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 10 0) tree60 = true :=
  Bool.and_eq_true_iff.mpr ⟨check61,check62⟩

def tree52 : Cover := .fork 3 2 tree53 tree60
theorem support52 : Supported 5 tree52 := ⟨support53,support60⟩
theorem check52 : guardTree 7 exceptions (lowerCut (lowerCut startLo 0 7) 9 1) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 10 0) tree52 = true :=
  Bool.and_eq_true_iff.mpr ⟨check53,check60⟩

def tree67 : Cover := .fork 1 3 tree68 tree69
theorem support67 : Supported 5 tree67 := ⟨support68,support69⟩
theorem check67 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 9 1) 10 1) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 0 7) 1 4) tree67 = true :=
  Bool.and_eq_true_iff.mpr ⟨check68,check69⟩

def tree66 : Cover := .fork 1 4 tree67 tree70
theorem support66 : Supported 5 tree66 := ⟨support67,support70⟩
theorem check66 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 9 1) 10 1) 6 2) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) 0 7) tree66 = true :=
  Bool.and_eq_true_iff.mpr ⟨check67,check70⟩

def tree65 : Cover := .fork 0 7 tree66 tree71
theorem support65 : Supported 5 tree65 := ⟨support66,support71⟩
theorem check65 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 9 1) 10 1) 6 2) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) tree65 = true :=
  Bool.and_eq_true_iff.mpr ⟨check66,check71⟩

def tree63 : Cover := .fork 6 1 tree64 tree65
theorem support63 : Supported 5 tree63 := ⟨support64,support65⟩
theorem check63 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 7) 9 1) 10 1) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) tree63 = true :=
  Bool.and_eq_true_iff.mpr ⟨check64,check65⟩

def tree51 : Cover := .fork 10 0 tree52 tree63
theorem support51 : Supported 5 tree51 := ⟨support52,support63⟩
theorem check51 : guardTree 7 exceptions (lowerCut (lowerCut startLo 0 7) 9 1) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) tree51 = true :=
  Bool.and_eq_true_iff.mpr ⟨check52,check63⟩

def tree45 : Cover := .fork 9 0 tree46 tree51
theorem support45 : Supported 5 tree45 := ⟨support46,support51⟩
theorem check45 : guardTree 7 exceptions (lowerCut startLo 0 7) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 11 0) tree45 = true :=
  Bool.and_eq_true_iff.mpr ⟨check46,check51⟩

def tree78 : Cover := .fork 2 1 tree79 tree80
theorem support78 : Supported 5 tree78 := ⟨support79,support80⟩
theorem check78 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 15 1) 17 1) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 4 1) 0 7) tree78 = true :=
  Bool.and_eq_true_iff.mpr ⟨check79,check80⟩

def tree76 : Cover := .fork 17 0 tree77 tree78
theorem support76 : Supported 5 tree76 := ⟨support77,support78⟩
theorem check76 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 15 1) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 4 1) 0 7) tree76 = true :=
  Bool.and_eq_true_iff.mpr ⟨check77,check78⟩

def tree82 : Cover := .fork 1 3 tree83 tree84
theorem support82 : Supported 5 tree82 := ⟨support83,support84⟩
theorem check82 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 15 1) 0 8) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 4 1) 0 8) tree82 = true :=
  Bool.and_eq_true_iff.mpr ⟨check83,check84⟩

def tree81 : Cover := .fork 0 8 tree82 tree85
theorem support81 : Supported 5 tree81 := ⟨support82,support85⟩
theorem check81 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 15 1) 0 8) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 4 1) tree81 = true :=
  Bool.and_eq_true_iff.mpr ⟨check82,check85⟩

def tree75 : Cover := .fork 0 7 tree76 tree81
theorem support75 : Supported 5 tree75 := ⟨support76,support81⟩
theorem check75 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 15 1) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 4 1) tree75 = true :=
  Bool.and_eq_true_iff.mpr ⟨check76,check81⟩

def tree73 : Cover := .fork 15 0 tree74 tree75
theorem support73 : Supported 5 tree73 := ⟨support74,support75⟩
theorem check73 : guardTree 7 exceptions (lowerCut (lowerCut startLo 0 7) 11 1) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 4 1) tree73 = true :=
  Bool.and_eq_true_iff.mpr ⟨check74,check75⟩

def tree91 : Cover := .fork 1 2 tree92 tree93
theorem support91 : Supported 5 tree91 := ⟨support92,support93⟩
theorem check91 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 4 2) 6 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 1 3) 0 7) 2 2) tree91 = true :=
  Bool.and_eq_true_iff.mpr ⟨check92,check93⟩

def tree90 : Cover := .fork 2 2 tree91 tree94
theorem support90 : Supported 5 tree90 := ⟨support91,support94⟩
theorem check90 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 4 2) 6 2) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 1 3) 0 7) tree90 = true :=
  Bool.and_eq_true_iff.mpr ⟨check91,check94⟩

def tree89 : Cover := .fork 0 7 tree90 tree95
theorem support89 : Supported 5 tree89 := ⟨support90,support95⟩
theorem check89 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 4 2) 6 2) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 1 3) tree89 = true :=
  Bool.and_eq_true_iff.mpr ⟨check90,check95⟩

def tree87 : Cover := .fork 6 1 tree88 tree89
theorem support87 : Supported 5 tree87 := ⟨support88,support89⟩
theorem check87 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 4 2) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) 1 3) tree87 = true :=
  Bool.and_eq_true_iff.mpr ⟨check88,check89⟩

def tree96 : Cover := .fork 0 7 tree97 tree98
theorem support96 : Supported 5 tree96 := ⟨support97,support98⟩
theorem check96 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 4 2) 1 4) (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) tree96 = true :=
  Bool.and_eq_true_iff.mpr ⟨check97,check98⟩

def tree86 : Cover := .fork 1 3 tree87 tree96
theorem support86 : Supported 5 tree86 := ⟨support87,support96⟩
theorem check86 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 7) 11 1) 4 2) (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) tree86 = true :=
  Bool.and_eq_true_iff.mpr ⟨check87,check96⟩

def tree72 : Cover := .fork 4 1 tree73 tree86
theorem support72 : Supported 5 tree72 := ⟨support73,support86⟩
theorem check72 : guardTree 7 exceptions (lowerCut (lowerCut startLo 0 7) 11 1) (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) tree72 = true :=
  Bool.and_eq_true_iff.mpr ⟨check73,check86⟩

def tree44 : Cover := .fork 11 0 tree45 tree72
theorem support44 : Supported 5 tree44 := ⟨support45,support72⟩
theorem check44 : guardTree 7 exceptions (lowerCut startLo 0 7) (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) tree44 = true :=
  Bool.and_eq_true_iff.mpr ⟨check45,check72⟩

def tree2 : Cover := .fork 0 6 tree3 tree44
theorem support2 : Supported 5 tree2 := ⟨support3,support44⟩
theorem check2 : guardTree 7 exceptions startLo (upperCut (upperCut (fun _ => tri 7) 2 3) 0 9) tree2 = true :=
  Bool.and_eq_true_iff.mpr ⟨check3,check44⟩

def tree101 : Cover := .fork 0 12 tree102 tree103
theorem support101 : Supported 5 tree101 := ⟨support102,support103⟩
theorem check101 : guardTree 7 exceptions (lowerCut startLo 0 10) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 7 0) 0 14) tree101 = true :=
  Bool.and_eq_true_iff.mpr ⟨check102,check103⟩

def tree100 : Cover := .fork 0 14 tree101 tree104
theorem support100 : Supported 5 tree100 := ⟨support101,support104⟩
theorem check100 : guardTree 7 exceptions (lowerCut startLo 0 10) (upperCut (upperCut (fun _ => tri 7) 2 3) 7 0) tree100 = true :=
  Bool.and_eq_true_iff.mpr ⟨check101,check104⟩

def tree108 : Cover := .fork 11 0 tree109 tree110
theorem support108 : Supported 5 tree108 := ⟨support109,support110⟩
theorem check108 : guardTree 7 exceptions (lowerCut (lowerCut startLo 0 10) 7 1) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 11) 1 4) 0 10) tree108 = true :=
  Bool.and_eq_true_iff.mpr ⟨check109,check110⟩

def tree111 : Cover := .fork 5 1 tree112 tree113
theorem support111 : Supported 5 tree111 := ⟨support112,support113⟩
theorem check111 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 0 11) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 11) 1 4) tree111 = true :=
  Bool.and_eq_true_iff.mpr ⟨check112,check113⟩

def tree107 : Cover := .fork 0 10 tree108 tree111
theorem support107 : Supported 5 tree107 := ⟨support108,support111⟩
theorem check107 : guardTree 7 exceptions (lowerCut (lowerCut startLo 0 10) 7 1) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 11) 1 4) tree107 = true :=
  Bool.and_eq_true_iff.mpr ⟨check108,check111⟩

def tree115 : Cover := .fork 0 10 tree116 tree117
theorem support115 : Supported 5 tree115 := ⟨support116,support117⟩
theorem check115 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 1 5) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 0 11) 2 2) tree115 = true :=
  Bool.and_eq_true_iff.mpr ⟨check116,check117⟩

def tree114 : Cover := .fork 2 2 tree115 tree118
theorem support114 : Supported 5 tree114 := ⟨support115,support118⟩
theorem check114 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 1 5) (upperCut (upperCut (fun _ => tri 7) 2 3) 0 11) tree114 = true :=
  Bool.and_eq_true_iff.mpr ⟨check115,check118⟩

def tree106 : Cover := .fork 1 4 tree107 tree114
theorem support106 : Supported 5 tree106 := ⟨support107,support114⟩
theorem check106 : guardTree 7 exceptions (lowerCut (lowerCut startLo 0 10) 7 1) (upperCut (upperCut (fun _ => tri 7) 2 3) 0 11) tree106 = true :=
  Bool.and_eq_true_iff.mpr ⟨check107,check114⟩

def tree121 : Cover := .fork 3 1 tree122 tree123
theorem support121 : Supported 5 tree121 := ⟨support122,support123⟩
theorem check121 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 0 12) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 1 3) 1 2) tree121 = true :=
  Bool.and_eq_true_iff.mpr ⟨check122,check123⟩

def tree125 : Cover := .fork 0 12 tree126 tree127
theorem support125 : Supported 5 tree125 := ⟨support126,support127⟩
theorem check125 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 0 12) 1 3) (upperCut (upperCut (upperCut (fun _ => tri 7) 2 3) 1 3) 0 13) tree125 = true :=
  Bool.and_eq_true_iff.mpr ⟨check126,check127⟩

def tree124 : Cover := .fork 0 13 tree125 tree128
theorem support124 : Supported 5 tree124 := ⟨support125,support128⟩
theorem check124 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 0 12) 1 3) (upperCut (upperCut (fun _ => tri 7) 2 3) 1 3) tree124 = true :=
  Bool.and_eq_true_iff.mpr ⟨check125,check128⟩

def tree120 : Cover := .fork 1 2 tree121 tree124
theorem support120 : Supported 5 tree120 := ⟨support121,support124⟩
theorem check120 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 0 12) (upperCut (upperCut (fun _ => tri 7) 2 3) 1 3) tree120 = true :=
  Bool.and_eq_true_iff.mpr ⟨check121,check124⟩

def tree131 : Cover := .fork 0 12 tree132 tree133
theorem support131 : Supported 5 tree131 := ⟨support132,support133⟩
theorem check131 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 0 12) 1 4) 3 2) (upperCut (fun _ => tri 7) 2 3) tree131 = true :=
  Bool.and_eq_true_iff.mpr ⟨check132,check133⟩

def tree129 : Cover := .fork 3 1 tree130 tree131
theorem support129 : Supported 5 tree129 := ⟨support130,support131⟩
theorem check129 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 0 12) 1 4) (upperCut (fun _ => tri 7) 2 3) tree129 = true :=
  Bool.and_eq_true_iff.mpr ⟨check130,check131⟩

def tree119 : Cover := .fork 1 3 tree120 tree129
theorem support119 : Supported 5 tree119 := ⟨support120,support129⟩
theorem check119 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 0 10) 7 1) 0 12) (upperCut (fun _ => tri 7) 2 3) tree119 = true :=
  Bool.and_eq_true_iff.mpr ⟨check120,check129⟩

def tree105 : Cover := .fork 0 11 tree106 tree119
theorem support105 : Supported 5 tree105 := ⟨support106,support119⟩
theorem check105 : guardTree 7 exceptions (lowerCut (lowerCut startLo 0 10) 7 1) (upperCut (fun _ => tri 7) 2 3) tree105 = true :=
  Bool.and_eq_true_iff.mpr ⟨check106,check119⟩

def tree99 : Cover := .fork 7 0 tree100 tree105
theorem support99 : Supported 5 tree99 := ⟨support100,support105⟩
theorem check99 : guardTree 7 exceptions (lowerCut startLo 0 10) (upperCut (fun _ => tri 7) 2 3) tree99 = true :=
  Bool.and_eq_true_iff.mpr ⟨check100,check105⟩

def tree1 : Cover := .fork 0 9 tree2 tree99
theorem support1 : Supported 5 tree1 := ⟨support2,support99⟩
theorem check1 : guardTree 7 exceptions startLo (upperCut (fun _ => tri 7) 2 3) tree1 = true :=
  Bool.and_eq_true_iff.mpr ⟨check2,check99⟩

def tree140 : Cover := .fork 3 2 tree141 tree142
theorem support140 : Supported 5 tree140 := ⟨support141,support142⟩
theorem check140 : guardTree 7 exceptions (lowerCut (lowerCut startLo 2 4) 7 1) (upperCut (upperCut (upperCut (upperCut (fun _ => tri 7) 5 1) 1 5) 0 7) 3 3) tree140 = true :=
  Bool.and_eq_true_iff.mpr ⟨check141,check142⟩

def tree143 : Cover := .fork 4 2 tree144 tree145
theorem support143 : Supported 5 tree143 := ⟨support144,support145⟩
theorem check143 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 3 4) (upperCut (upperCut (upperCut (fun _ => tri 7) 5 1) 1 5) 0 7) tree143 = true :=
  Bool.and_eq_true_iff.mpr ⟨check144,check145⟩

def tree139 : Cover := .fork 3 3 tree140 tree143
theorem support139 : Supported 5 tree139 := ⟨support140,support143⟩
theorem check139 : guardTree 7 exceptions (lowerCut (lowerCut startLo 2 4) 7 1) (upperCut (upperCut (upperCut (fun _ => tri 7) 5 1) 1 5) 0 7) tree139 = true :=
  Bool.and_eq_true_iff.mpr ⟨check140,check143⟩

def tree146 : Cover := .fork 0 9 tree147 tree148
theorem support146 : Supported 5 tree146 := ⟨support147,support148⟩
theorem check146 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 0 8) (upperCut (upperCut (fun _ => tri 7) 5 1) 1 5) tree146 = true :=
  Bool.and_eq_true_iff.mpr ⟨check147,check148⟩

def tree138 : Cover := .fork 0 7 tree139 tree146
theorem support138 : Supported 5 tree138 := ⟨support139,support146⟩
theorem check138 : guardTree 7 exceptions (lowerCut (lowerCut startLo 2 4) 7 1) (upperCut (upperCut (fun _ => tri 7) 5 1) 1 5) tree138 = true :=
  Bool.and_eq_true_iff.mpr ⟨check139,check146⟩

def tree149 : Cover := .fork 3 2 tree150 tree151
theorem support149 : Supported 5 tree149 := ⟨support150,support151⟩
theorem check149 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 1 6) (upperCut (fun _ => tri 7) 5 1) tree149 = true :=
  Bool.and_eq_true_iff.mpr ⟨check150,check151⟩

def tree137 : Cover := .fork 1 5 tree138 tree149
theorem support137 : Supported 5 tree137 := ⟨support138,support149⟩
theorem check137 : guardTree 7 exceptions (lowerCut (lowerCut startLo 2 4) 7 1) (upperCut (fun _ => tri 7) 5 1) tree137 = true :=
  Bool.and_eq_true_iff.mpr ⟨check138,check149⟩

def tree160 : Cover := .fork 7 1 tree161 tree162
theorem support160 : Supported 5 tree160 := ⟨support161,support162⟩
theorem check160 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 9 1) 1 5) 6 2) (upperCut (upperCut (fun _ => tri 7) 4 2) 3 2) tree160 = true :=
  Bool.and_eq_true_iff.mpr ⟨check161,check162⟩

def tree158 : Cover := .fork 6 1 tree159 tree160
theorem support158 : Supported 5 tree158 := ⟨support159,support160⟩
theorem check158 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 9 1) 1 5) (upperCut (upperCut (fun _ => tri 7) 4 2) 3 2) tree158 = true :=
  Bool.and_eq_true_iff.mpr ⟨check159,check160⟩

def tree156 : Cover := .fork 1 4 tree157 tree158
theorem support156 : Supported 5 tree156 := ⟨support157,support158⟩
theorem check156 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 9 1) (upperCut (upperCut (fun _ => tri 7) 4 2) 3 2) tree156 = true :=
  Bool.and_eq_true_iff.mpr ⟨check157,check158⟩

def tree165 : Cover := .fork 10 0 tree166 tree167
theorem support165 : Supported 5 tree165 := ⟨support166,support167⟩
theorem check165 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 9 1) 3 3) (upperCut (upperCut (upperCut (fun _ => tri 7) 4 2) 0 5) 11 0) tree165 = true :=
  Bool.and_eq_true_iff.mpr ⟨check166,check167⟩

def tree164 : Cover := .fork 11 0 tree165 tree168
theorem support164 : Supported 5 tree164 := ⟨support165,support168⟩
theorem check164 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 9 1) 3 3) (upperCut (upperCut (fun _ => tri 7) 4 2) 0 5) tree164 = true :=
  Bool.and_eq_true_iff.mpr ⟨check165,check168⟩

def tree163 : Cover := .fork 0 5 tree164 tree169
theorem support163 : Supported 5 tree163 := ⟨support164,support169⟩
theorem check163 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 9 1) 3 3) (upperCut (fun _ => tri 7) 4 2) tree163 = true :=
  Bool.and_eq_true_iff.mpr ⟨check164,check169⟩

def tree155 : Cover := .fork 3 2 tree156 tree163
theorem support155 : Supported 5 tree155 := ⟨support156,support163⟩
theorem check155 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 9 1) (upperCut (fun _ => tri 7) 4 2) tree155 = true :=
  Bool.and_eq_true_iff.mpr ⟨check156,check163⟩

def tree153 : Cover := .fork 9 0 tree154 tree155
theorem support153 : Supported 5 tree153 := ⟨support154,support155⟩
theorem check153 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) (upperCut (fun _ => tri 7) 4 2) tree153 = true :=
  Bool.and_eq_true_iff.mpr ⟨check154,check155⟩

def tree176 : Cover := .fork 0 4 tree177 tree178
theorem support176 : Supported 5 tree176 := ⟨support177,support178⟩
theorem check176 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 4 3) 9 1) 5 3) (upperCut (upperCut (fun _ => tri 7) 0 5) 3 3) tree176 = true :=
  Bool.and_eq_true_iff.mpr ⟨check177,check178⟩

def tree174 : Cover := .fork 5 2 tree175 tree176
theorem support174 : Supported 5 tree174 := ⟨support175,support176⟩
theorem check174 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 4 3) 9 1) (upperCut (upperCut (fun _ => tri 7) 0 5) 3 3) tree174 = true :=
  Bool.and_eq_true_iff.mpr ⟨check175,check176⟩

def tree179 : Cover := .fork 0 4 tree180 tree181
theorem support179 : Supported 5 tree179 := ⟨support180,support181⟩
theorem check179 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 4 3) 9 1) 3 4) (upperCut (fun _ => tri 7) 0 5) tree179 = true :=
  Bool.and_eq_true_iff.mpr ⟨check180,check181⟩

def tree173 : Cover := .fork 3 3 tree174 tree179
theorem support173 : Supported 5 tree173 := ⟨support174,support179⟩
theorem check173 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 4 3) 9 1) (upperCut (fun _ => tri 7) 0 5) tree173 = true :=
  Bool.and_eq_true_iff.mpr ⟨check174,check179⟩

def tree171 : Cover := .fork 9 0 tree172 tree173
theorem support171 : Supported 5 tree171 := ⟨support172,support173⟩
theorem check171 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 4 3) (upperCut (fun _ => tri 7) 0 5) tree171 = true :=
  Bool.and_eq_true_iff.mpr ⟨check172,check173⟩

def tree182 : Cover := .fork 0 6 tree183 tree184
theorem support182 : Supported 5 tree182 := ⟨support183,support184⟩
theorem check182 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 4 3) 0 6) (fun _ => tri 7) tree182 = true :=
  Bool.and_eq_true_iff.mpr ⟨check183,check184⟩

def tree170 : Cover := .fork 0 5 tree171 tree182
theorem support170 : Supported 5 tree170 := ⟨support171,support182⟩
theorem check170 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) 4 3) (fun _ => tri 7) tree170 = true :=
  Bool.and_eq_true_iff.mpr ⟨check171,check182⟩

def tree152 : Cover := .fork 4 2 tree153 tree170
theorem support152 : Supported 5 tree152 := ⟨support153,support170⟩
theorem check152 : guardTree 7 exceptions (lowerCut (lowerCut (lowerCut startLo 2 4) 7 1) 5 2) (fun _ => tri 7) tree152 = true :=
  Bool.and_eq_true_iff.mpr ⟨check153,check170⟩

def tree136 : Cover := .fork 5 1 tree137 tree152
theorem support136 : Supported 5 tree136 := ⟨support137,support152⟩
theorem check136 : guardTree 7 exceptions (lowerCut (lowerCut startLo 2 4) 7 1) (fun _ => tri 7) tree136 = true :=
  Bool.and_eq_true_iff.mpr ⟨check137,check152⟩

def tree134 : Cover := .fork 7 0 tree135 tree136
theorem support134 : Supported 5 tree134 := ⟨support135,support136⟩
theorem check134 : guardTree 7 exceptions (lowerCut startLo 2 4) (fun _ => tri 7) tree134 = true :=
  Bool.and_eq_true_iff.mpr ⟨check135,check136⟩

def tree0 : Cover := .fork 2 3 tree1 tree134
theorem support0 : Supported 5 tree0 := ⟨support1,support134⟩
theorem check0 : guardTree 7 exceptions startLo (fun _ => tri 7) tree0 = true :=
  Bool.and_eq_true_iff.mpr ⟨check1,check134⟩


theorem guarded {μ : YoungDiagram} (reg : RegularCyclicShape 7 μ)
    (out : μ.rowLens ∉ exceptions) (a : Tableau (staircase 7).card μ) :
    ∀ p,HasSignedCyclic a p :=
  guarded_level (h:=5) (by decide) exceptions tree0 support0 check0 reg out a

#print axioms guarded
end
end KiwiLean.S0047.BaseCert.Seven
