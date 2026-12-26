import KiwiLean.S0047.FiniteAtlas27Source11
namespace KiwiLean.S0047.FiniteAtlas27
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node959632x674080 : directEndpoint [5,3,3,3,2,2,1,1] [6,3,3,3,3,2] = (-1 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-2),([5,2,2,1,1,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x10532,node16208x10532,by simp⟩

theorem node925824x674080 : directEndpoint [8,6,4,1,1] [6,3,3,3,3,2] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x86282304 : directEndpoint [8,6,4,3,2,2,1,1] [7,6,3,3,3,3,2] = (-2 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-1),([8,6,4,1,1],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x674080,node925824x674080,by simp⟩

theorem pass86282304 : sourceCheck [7,6,3,3,3,3,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x86282304]
  decide +kernel

theorem node959632x1047872 : directEndpoint [5,3,3,3,2,2,1,1] [7,2,2,1,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8186,by simp⟩

theorem node925824x1047872 : directEndpoint [8,6,4,1,1] [7,2,2,1,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134127680 : directEndpoint [8,6,4,3,2,2,1,1] [7,7,2,2,1,1,1,1,1,1,1,1,1] = (-224 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-112),([8,6,4,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1047872,node925824x1047872,by simp⟩

theorem pass134127680 : sourceCheck [7,7,2,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134127680]
  decide +kernel

theorem node959632x1037632 : directEndpoint [5,3,3,3,2,2,1,1] [7,2,2,2,2,1,1,1,1,1] = (-48 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8106,by simp⟩

theorem node925824x1037632 : directEndpoint [8,6,4,1,1] [7,2,2,2,2,1,1,1,1,1] = (-48 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x132816960 : directEndpoint [8,6,4,3,2,2,1,1] [7,7,2,2,2,2,1,1,1,1,1] = (-96 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-48),([8,6,4,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1037632,node925824x1037632,by simp⟩

theorem pass132816960 : sourceCheck [7,7,2,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132816960]
  decide +kernel

theorem node959632x873792 : directEndpoint [5,3,3,3,2,2,1,1] [7,2,2,2,2,2,2,1] = (80 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x6826,by simp⟩

theorem node925824x873792 : directEndpoint [8,6,4,1,1] [7,2,2,2,2,2,2,1] = (80 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x111845440 : directEndpoint [8,6,4,3,2,2,1,1] [7,7,2,2,2,2,2,2,1] = (160 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],80),([8,6,4,1,1],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x873792,node925824x873792,by simp⟩

theorem pass111845440 : sourceCheck [7,7,2,2,2,2,2,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x111845440]
  decide +kernel


def rows105 : List (List ℕ) := [[7,6,3,3,3,2,2,1],[7,6,3,3,3,3,1,1],[7,6,3,3,3,3,2],[7,6,4,1,1,1,1,1,1,1,1,1,1],[7,6,4,2,1,1,1,1,1,1,1,1],[7,6,4,2,2,1,1,1,1,1,1],[7,6,4,2,2,2,1,1,1,1],[7,6,4,2,2,2,2,1,1],[7,6,4,2,2,2,2,2],[7,6,4,3,1,1,1,1,1,1,1],[7,6,4,3,2,1,1,1,1,1],[7,6,4,3,2,2,1,1,1],[7,6,4,3,2,2,2,1],[7,6,4,3,3,1,1,1,1],[7,6,4,3,3,2,1,1],[7,6,4,3,3,2,2]]
theorem src105 : rows105.all sourceCheck = true := by
  simp only [rows105,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,pass86282304,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm105 : (rows105.map (sourceTerm 27 X)).sum = (64057193984236514181120000 : ℤ) := by decide +kernel
theorem pos105 : (rows105.map (finiteEnergyTerm 27 X true)).sum = (23010352181285692311544135680000 : ℤ) := by decide +kernel
theorem neg105 : (rows105.map (finiteEnergyTerm 27 X false)).sum = (22923050291714400474827980800000 : ℤ) := by decide +kernel

def rows106 : List (List ℕ) := [[7,6,4,3,3,3,1],[7,6,4,4,1,1,1,1,1,1],[7,6,4,4,2,1,1,1,1],[7,6,4,4,2,2,1,1],[7,6,4,4,2,2,2],[7,6,4,4,3,1,1,1],[7,6,4,4,3,2,1],[7,6,4,4,3,3],[7,6,4,4,4,1,1],[7,6,4,4,4,2],[7,6,5,1,1,1,1,1,1,1,1,1],[7,6,5,2,1,1,1,1,1,1,1],[7,6,5,2,2,1,1,1,1,1],[7,6,5,2,2,2,1,1,1],[7,6,5,2,2,2,2,1],[7,6,5,3,1,1,1,1,1,1]]
theorem src106 : rows106.all sourceCheck = true := by decide +kernel
theorem norm106 : (rows106.map (sourceTerm 27 X)).sum = (80900632899240742748160000 : ℤ) := by decide +kernel
theorem pos106 : (rows106.map (finiteEnergyTerm 27 X true)).sum = (42396266336539428362649600000 : ℤ) := by decide +kernel
theorem neg106 : (rows106.map (finiteEnergyTerm 27 X false)).sum = (47576028466104018948587520000 : ℤ) := by decide +kernel

def rows107 : List (List ℕ) := [[7,6,5,3,2,1,1,1,1],[7,6,5,3,2,2,1,1],[7,6,5,3,2,2,2],[7,6,5,3,3,1,1,1],[7,6,5,3,3,2,1],[7,6,5,3,3,3],[7,6,5,4,1,1,1,1,1],[7,6,5,4,2,1,1,1],[7,6,5,4,2,2,1],[7,6,5,4,3,1,1],[7,6,5,4,3,2],[7,6,5,4,4,1],[7,6,5,5,1,1,1,1],[7,6,5,5,2,1,1],[7,6,5,5,2,2],[7,6,5,5,3,1]]
theorem src107 : rows107.all sourceCheck = true := by decide +kernel
theorem norm107 : (rows107.map (sourceTerm 27 X)).sum = (71440201685284426874880000 : ℤ) := by decide +kernel
theorem pos107 : (rows107.map (finiteEnergyTerm 27 X true)).sum = (9459137206206896038871040000 : ℤ) := by decide +kernel
theorem neg107 : (rows107.map (finiteEnergyTerm 27 X false)).sum = (8260785436002125007421440000 : ℤ) := by decide +kernel

def rows108 : List (List ℕ) := [[7,6,5,5,4],[7,6,6,1,1,1,1,1,1,1,1],[7,6,6,2,1,1,1,1,1,1],[7,6,6,2,2,1,1,1,1],[7,6,6,2,2,2,1,1],[7,6,6,2,2,2,2],[7,6,6,3,1,1,1,1,1],[7,6,6,3,2,1,1,1],[7,6,6,3,2,2,1],[7,6,6,3,3,1,1],[7,6,6,3,3,2],[7,6,6,4,1,1,1,1],[7,6,6,4,2,1,1],[7,6,6,4,2,2],[7,6,6,4,3,1],[7,6,6,4,4]]
theorem src108 : rows108.all sourceCheck = true := by decide +kernel
theorem norm108 : (rows108.map (sourceTerm 27 X)).sum = (70740614456799498731520000 : ℤ) := by decide +kernel
theorem pos108 : (rows108.map (finiteEnergyTerm 27 X true)).sum = (25252465208151609775226880000 : ℤ) := by decide +kernel
theorem neg108 : (rows108.map (finiteEnergyTerm 27 X false)).sum = (15969518816815365606604800000 : ℤ) := by decide +kernel

def rows109 : List (List ℕ) := [[7,6,6,5,1,1,1],[7,6,6,5,2,1],[7,6,6,5,3],[7,6,6,6,1,1],[7,6,6,6,2],[7,7,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,7,2,1,1,1,1,1,1,1,1,1,1,1],[7,7,2,2,1,1,1,1,1,1,1,1,1],[7,7,2,2,2,1,1,1,1,1,1,1],[7,7,2,2,2,2,1,1,1,1,1],[7,7,2,2,2,2,2,1,1,1],[7,7,2,2,2,2,2,2,1],[7,7,3,1,1,1,1,1,1,1,1,1,1],[7,7,3,2,1,1,1,1,1,1,1,1],[7,7,3,2,2,1,1,1,1,1,1],[7,7,3,2,2,2,1,1,1,1]]
theorem src109 : rows109.all sourceCheck = true := by
  simp only [rows109,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,pass134127680,by decide +kernel,pass132816960,by decide +kernel,pass111845440,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm109 : (rows109.map (sourceTerm 27 X)).sum = (212166973783850658693120000 : ℤ) := by decide +kernel
theorem pos109 : (rows109.map (finiteEnergyTerm 27 X true)).sum = (18810684842055930423472938024960000 : ℤ) := by decide +kernel
theorem neg109 : (rows109.map (finiteEnergyTerm 27 X false)).sum = (18797460728379255588938958766080000 : ℤ) := by decide +kernel

def rows110 : List (List ℕ) := [[7,7,3,2,2,2,2,1,1],[7,7,3,2,2,2,2,2],[7,7,3,3,1,1,1,1,1,1,1],[7,7,3,3,2,1,1,1,1,1],[7,7,3,3,2,2,1,1,1],[7,7,3,3,2,2,2,1],[7,7,3,3,3,1,1,1,1],[7,7,3,3,3,2,1,1],[7,7,3,3,3,2,2],[7,7,3,3,3,3,1],[7,7,4,1,1,1,1,1,1,1,1,1],[7,7,4,2,1,1,1,1,1,1,1],[7,7,4,2,2,1,1,1,1,1],[7,7,4,2,2,2,1,1,1],[7,7,4,2,2,2,2,1],[7,7,4,3,1,1,1,1,1,1]]
theorem src110 : rows110.all sourceCheck = true := by decide +kernel
theorem norm110 : (rows110.map (sourceTerm 27 X)).sum = (20301747022699875532800000 : ℤ) := by decide +kernel
theorem pos110 : (rows110.map (finiteEnergyTerm 27 X true)).sum = (69078065984400022437888000000 : ℤ) := by decide +kernel
theorem neg110 : (rows110.map (finiteEnergyTerm 27 X false)).sum = (72001517555668804514611200000 : ℤ) := by decide +kernel

def rows111 : List (List ℕ) := [[7,7,4,3,2,1,1,1,1],[7,7,4,3,2,2,1,1],[7,7,4,3,2,2,2],[7,7,4,3,3,1,1,1],[7,7,4,3,3,2,1],[7,7,4,3,3,3],[7,7,4,4,1,1,1,1,1],[7,7,4,4,2,1,1,1],[7,7,4,4,2,2,1],[7,7,4,4,3,1,1],[7,7,4,4,3,2],[7,7,4,4,4,1],[7,7,5,1,1,1,1,1,1,1,1],[7,7,5,2,1,1,1,1,1,1],[7,7,5,2,2,1,1,1,1],[7,7,5,2,2,2,1,1]]
theorem src111 : rows111.all sourceCheck = true := by decide +kernel
theorem norm111 : (rows111.map (sourceTerm 27 X)).sum = (36543144640859775959040000 : ℤ) := by decide +kernel
theorem pos111 : (rows111.map (finiteEnergyTerm 27 X true)).sum = (125418815886758142966497280000 : ℤ) := by decide +kernel
theorem neg111 : (rows111.map (finiteEnergyTerm 27 X false)).sum = (109047487087652963336847360000 : ℤ) := by decide +kernel

def rows112 : List (List ℕ) := [[7,7,5,2,2,2,2],[7,7,5,3,1,1,1,1,1],[7,7,5,3,2,1,1,1],[7,7,5,3,2,2,1],[7,7,5,3,3,1,1],[7,7,5,3,3,2],[7,7,5,4,1,1,1,1],[7,7,5,4,2,1,1],[7,7,5,4,2,2],[7,7,5,4,3,1],[7,7,5,4,4],[7,7,5,5,1,1,1],[7,7,5,5,2,1],[7,7,5,5,3],[7,7,6,1,1,1,1,1,1,1],[7,7,6,2,1,1,1,1,1]]
theorem src112 : rows112.all sourceCheck = true := by decide +kernel
theorem norm112 : (rows112.map (sourceTerm 27 X)).sum = (120493612059051153162240000 : ℤ) := by decide +kernel
theorem pos112 : (rows112.map (finiteEnergyTerm 27 X true)).sum = (31703317889821221307023360000 : ℤ) := by decide +kernel
theorem neg112 : (rows112.map (finiteEnergyTerm 27 X false)).sum = (35179854893492205398261760000 : ℤ) := by decide +kernel

def rows113 : List (List ℕ) := [[7,7,6,2,2,1,1,1],[7,7,6,2,2,2,1],[7,7,6,3,1,1,1,1],[7,7,6,3,2,1,1],[7,7,6,3,2,2],[7,7,6,3,3,1],[7,7,6,4,1,1,1],[7,7,6,4,2,1],[7,7,6,4,3],[7,7,6,5,1,1],[7,7,6,5,2],[7,7,6,6,1],[7,7,7,1,1,1,1,1,1],[7,7,7,2,1,1,1,1],[7,7,7,2,2,1,1],[7,7,7,2,2,2]]
theorem src113 : rows113.all sourceCheck = true := by decide +kernel
theorem norm113 : (rows113.map (sourceTerm 27 X)).sum = (79012204628886002073600000 : ℤ) := by decide +kernel
theorem pos113 : (rows113.map (finiteEnergyTerm 27 X true)).sum = (3099582944087340456345600000 : ℤ) := by decide +kernel
theorem neg113 : (rows113.map (finiteEnergyTerm 27 X false)).sum = (7761303017191614578688000000 : ℤ) := by decide +kernel

#print axioms neg113
end
end KiwiLean.S0047.FiniteAtlas27
