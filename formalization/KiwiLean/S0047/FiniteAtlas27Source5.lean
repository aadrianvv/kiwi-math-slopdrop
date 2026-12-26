import KiwiLean.S0047.FiniteAtlas27Tree18
import KiwiLean.S0047.FiniteEndpointFacts
import KiwiLean.S0047.FiniteAtlas27Data
namespace KiwiLean.S0047.FiniteAtlas27
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows42 : List (List ℕ) := [[4,4,2,2,2,2,2,2,1,1,1,1,1,1,1],[4,4,2,2,2,2,2,2,2,1,1,1,1,1],[4,4,2,2,2,2,2,2,2,2,1,1,1],[4,4,2,2,2,2,2,2,2,2,2,1],[4,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,2,2,2,1,1,1,1,1,1,1,1],[4,4,3,2,2,2,2,2,1,1,1,1,1,1],[4,4,3,2,2,2,2,2,2,1,1,1,1],[4,4,3,2,2,2,2,2,2,2,1,1]]
theorem src42 : rows42.all sourceCheck = true := by
  simp only [rows42,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass133868168,by decide +kernel,pass128625288,by decide +kernel,by decide +kernel,by decide +kernel,pass134206600,by decide +kernel,pass134042760,by decide +kernel,pass131421320,by decide +kernel⟩
theorem norm42 : (rows42.map (sourceTerm 27 X)).sum = (81394016022113839140096000 : ℤ) := by decide +kernel
theorem pos42 : (rows42.map (finiteEnergyTerm 27 X true)).sum = (1672703653210900060802851497874176000 : ℤ) := by decide +kernel
theorem neg42 : (rows42.map (finiteEnergyTerm 27 X false)).sum = (1585677312470262400437098917810944000 : ℤ) := by decide +kernel

def rows43 : List (List ℕ) := [[4,4,3,2,2,2,2,2,2,2,2],[4,4,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,3,2,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,3,2,2,1,1,1,1,1,1,1,1,1],[4,4,3,3,2,2,2,1,1,1,1,1,1,1],[4,4,3,3,2,2,2,2,1,1,1,1,1],[4,4,3,3,2,2,2,2,2,1,1,1],[4,4,3,3,2,2,2,2,2,2,1],[4,4,3,3,3,1,1,1,1,1,1,1,1,1,1],[4,4,3,3,3,2,1,1,1,1,1,1,1,1],[4,4,3,3,3,2,2,1,1,1,1,1,1],[4,4,3,3,3,2,2,2,1,1,1,1],[4,4,3,3,3,2,2,2,2,1,1],[4,4,3,3,3,2,2,2,2,2],[4,4,3,3,3,3,1,1,1,1,1,1,1],[4,4,3,3,3,3,2,1,1,1,1,1]]
theorem src43 : rows43.all sourceCheck = true := by
  simp only [rows43,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass89478280,by decide +kernel,by decide +kernel,pass134128776,by decide +kernel,pass132818056,by decide +kernel,by decide +kernel,pass134161544,by decide +kernel,pass133506184,by decide +kernel,pass123020424,by decide +kernel,pass133768328,by decide +kernel⟩
theorem norm43 : (rows43.map (sourceTerm 27 X)).sum = (52463414206591016428800000 : ℤ) := by decide +kernel
theorem pos43 : (rows43.map (finiteEnergyTerm 27 X true)).sum = (5498620240198744384651251406080000 : ℤ) := by decide +kernel
theorem neg43 : (rows43.map (finiteEnergyTerm 27 X false)).sum = (6090515751260472272221660058880000 : ℤ) := by decide +kernel

def rows44 : List (List ℕ) := [[4,4,3,3,3,3,2,2,1,1,1],[4,4,3,3,3,3,2,2,2,1],[4,4,3,3,3,3,3,1,1,1,1],[4,4,3,3,3,3,3,2,1,1],[4,4,3,3,3,3,3,2,2],[4,4,3,3,3,3,3,3,1],[4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,4,2,2,1,1,1,1,1,1,1,1,1,1,1],[4,4,4,2,2,2,1,1,1,1,1,1,1,1,1],[4,4,4,2,2,2,2,1,1,1,1,1,1,1],[4,4,4,2,2,2,2,2,1,1,1,1,1],[4,4,4,2,2,2,2,2,2,1,1,1],[4,4,4,2,2,2,2,2,2,2,1],[4,4,4,3,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,4,3,2,1,1,1,1,1,1,1,1,1,1]]
theorem src44 : rows44.all sourceCheck = true := by
  simp only [rows44,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass128525448,by decide +kernel,pass130622600,by decide +kernel,pass88679560,pass105456776,by decide +kernel,by decide +kernel,by decide +kernel,pass134129800,by decide +kernel,pass132819080,by decide +kernel,by decide +kernel,by decide +kernel,pass134170760⟩
theorem norm44 : (rows44.map (sourceTerm 27 X)).sum = (100132523536162147430400000 : ℤ) := by decide +kernel
theorem pos44 : (rows44.map (finiteEnergyTerm 27 X true)).sum = (816217829609068521130988062771200000 : ℤ) := by decide +kernel
theorem neg44 : (rows44.map (finiteEnergyTerm 27 X false)).sum = (818444205308772420299383785523200000 : ℤ) := by decide +kernel

def rows45 : List (List ℕ) := [[4,4,4,3,2,2,1,1,1,1,1,1,1,1],[4,4,4,3,2,2,2,1,1,1,1,1,1],[4,4,4,3,2,2,2,2,1,1,1,1],[4,4,4,3,2,2,2,2,2,1,1],[4,4,4,3,2,2,2,2,2,2],[4,4,4,3,3,1,1,1,1,1,1,1,1,1],[4,4,4,3,3,2,1,1,1,1,1,1,1],[4,4,4,3,3,2,2,1,1,1,1,1],[4,4,4,3,3,2,2,2,1,1,1],[4,4,4,3,3,2,2,2,2,1],[4,4,4,3,3,3,1,1,1,1,1,1],[4,4,4,3,3,3,2,1,1,1,1],[4,4,4,3,3,3,2,2,1,1],[4,4,4,3,3,3,2,2,2],[4,4,4,3,3,3,3,1,1,1],[4,4,4,3,3,3,3,2,1]]
theorem src45 : rows45.all sourceCheck = true := by
  simp only [rows45,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass133515400,by decide +kernel,pass123029640,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm45 : (rows45.map (sourceTerm 27 X)).sum = (51249956140109280153600000 : ℤ) := by decide +kernel
theorem pos45 : (rows45.map (finiteEnergyTerm 27 X true)).sum = (323947713058762497353403955200000 : ℤ) := by decide +kernel
theorem neg45 : (rows45.map (finiteEnergyTerm 27 X false)).sum = (314968735413008977107602995200000 : ℤ) := by decide +kernel

def rows46 : List (List ℕ) := [[4,4,4,3,3,3,3,3],[4,4,4,4,1,1,1,1,1,1,1,1,1,1,1],[4,4,4,4,2,1,1,1,1,1,1,1,1,1],[4,4,4,4,2,2,1,1,1,1,1,1,1],[4,4,4,4,2,2,2,1,1,1,1,1],[4,4,4,4,2,2,2,2,1,1,1],[4,4,4,4,2,2,2,2,2,1],[4,4,4,4,3,1,1,1,1,1,1,1,1],[4,4,4,4,3,2,1,1,1,1,1,1],[4,4,4,4,3,2,2,1,1,1,1],[4,4,4,4,3,2,2,2,1,1],[4,4,4,4,3,2,2,2,2],[4,4,4,4,3,3,1,1,1,1,1],[4,4,4,4,3,3,2,1,1,1],[4,4,4,4,3,3,2,2,1],[4,4,4,4,3,3,3,1,1]]
theorem src46 : rows46.all sourceCheck = true := by decide +kernel
theorem norm46 : (rows46.map (sourceTerm 27 X)).sum = (198107928236902013890560000 : ℤ) := by decide +kernel
theorem pos46 : (rows46.map (finiteEnergyTerm 27 X true)).sum = (2046729845527364385356337008640000 : ℤ) := by decide +kernel
theorem neg46 : (rows46.map (finiteEnergyTerm 27 X false)).sum = (2459406040106397528392349143040000 : ℤ) := by decide +kernel

def rows47 : List (List ℕ) := [[4,4,4,4,3,3,3,2],[4,4,4,4,4,1,1,1,1,1,1,1],[4,4,4,4,4,2,1,1,1,1,1],[4,4,4,4,4,2,2,1,1,1],[4,4,4,4,4,2,2,2,1],[4,4,4,4,4,3,1,1,1,1],[4,4,4,4,4,3,2,1,1],[4,4,4,4,4,3,2,2],[4,4,4,4,4,3,3,1],[4,4,4,4,4,4,1,1,1],[4,4,4,4,4,4,2,1],[4,4,4,4,4,4,3]]
theorem src47 : rows47.all sourceCheck = true := by decide +kernel
theorem norm47 : (rows47.map (sourceTerm 27 X)).sum = (108699651631780425216000000 : ℤ) := by decide +kernel
theorem pos47 : (rows47.map (finiteEnergyTerm 27 X true)).sum = (119203289341776050880268800000000 : ℤ) := by decide +kernel
theorem neg47 : (rows47.map (finiteEnergyTerm 27 X false)).sum = (115550981046948228593011200000000 : ℤ) := by decide +kernel

def rows48 : List (List ℕ) := [[5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src48 : rows48.all sourceCheck = true := by decide +kernel
theorem norm48 : (rows48.map (sourceTerm 27 X)).sum = (35291267477841274099200000 : ℤ) := by decide +kernel
theorem pos48 : (rows48.map (finiteEnergyTerm 27 X true)).sum = (642818427478882904638546689439616367859200000 : ℤ) := by decide +kernel
theorem neg48 : (rows48.map (finiteEnergyTerm 27 X false)).sum = (642818428081356168104717010662010244339200000 : ℤ) := by decide +kernel

def rows49 : List (List ℕ) := [[5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src49 : rows49.all sourceCheck = true := by decide +kernel
theorem norm49 : (rows49.map (sourceTerm 27 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos49 : (rows49.map (finiteEnergyTerm 27 X true)).sum = (8152282787381334316915200000 : ℤ) := by decide +kernel
theorem neg49 : (rows49.map (finiteEnergyTerm 27 X false)).sum = (8152282787381334316915200000 : ℤ) := by decide +kernel

def rows50 : List (List ℕ) := [[5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src50 : rows50.all sourceCheck = true := by decide +kernel
theorem norm50 : (rows50.map (sourceTerm 27 X)).sum = (87305883805173156963840000 : ℤ) := by decide +kernel
theorem pos50 : (rows50.map (finiteEnergyTerm 27 X true)).sum = (179268275799309873517096087605873600000000 : ℤ) := by decide +kernel
theorem neg50 : (rows50.map (finiteEnergyTerm 27 X false)).sum = (179269766237724105229129299842882496000000 : ℤ) := by decide +kernel

#print axioms neg50
end
end KiwiLean.S0047.FiniteAtlas27
