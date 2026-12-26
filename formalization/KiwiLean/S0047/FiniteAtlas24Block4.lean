import KiwiLean.S0047.FiniteAtlas24Tree6
import KiwiLean.S0047.FiniteAtlas24Data
namespace KiwiLean.S0047.FiniteAtlas24
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def rows40 : List (List ℕ) := [[4,4,2,2,2,2,2,2,2,1,1],[4,4,2,2,2,2,2,2,2,2],[4,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,2,1,1,1,1,1,1,1,1,1],[4,4,3,2,2,2,1,1,1,1,1,1,1],[4,4,3,2,2,2,2,1,1,1,1,1],[4,4,3,2,2,2,2,2,1,1,1],[4,4,3,2,2,2,2,2,2,1],[4,4,3,3,1,1,1,1,1,1,1,1,1,1],[4,4,3,3,2,1,1,1,1,1,1,1,1],[4,4,3,3,2,2,1,1,1,1,1,1],[4,4,3,3,2,2,2,1,1,1,1]]
theorem src40 : rows40.all sourceCheck = true := by decide +kernel
theorem norm40 : (rows40.map (sourceTerm 24 X)).sum = (12528022863854793556800 : ℤ) := by decide +kernel
theorem pos40 : (rows40.map (finiteEnergyTerm 24 X true)).sum = (3600300390305307934151465697600 : ℤ) := by decide +kernel
theorem neg40 : (rows40.map (finiteEnergyTerm 24 X false)).sum = (3617611905936555103095768110400 : ℤ) := by decide +kernel
theorem trg40 : rows40.all targetCheck = true := by decide +kernel

def rows41 : List (List ℕ) := [[4,4,3,3,2,2,2,2,1,1],[4,4,3,3,2,2,2,2,2],[4,4,3,3,3,1,1,1,1,1,1,1],[4,4,3,3,3,2,1,1,1,1,1],[4,4,3,3,3,2,2,1,1,1],[4,4,3,3,3,2,2,2,1],[4,4,3,3,3,3,1,1,1,1],[4,4,3,3,3,3,2,1,1],[4,4,3,3,3,3,2,2],[4,4,3,3,3,3,3,1],[4,4,4,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,4,2,1,1,1,1,1,1,1,1,1,1],[4,4,4,2,2,1,1,1,1,1,1,1,1],[4,4,4,2,2,2,1,1,1,1,1,1],[4,4,4,2,2,2,2,1,1,1,1],[4,4,4,2,2,2,2,2,1,1]]
theorem src41 : rows41.all sourceCheck = true := by decide +kernel
theorem norm41 : (rows41.map (sourceTerm 24 X)).sum = (7073527258599375974400 : ℤ) := by decide +kernel
theorem pos41 : (rows41.map (finiteEnergyTerm 24 X true)).sum = (30139158501200627920872230400 : ℤ) := by decide +kernel
theorem neg41 : (rows41.map (finiteEnergyTerm 24 X false)).sum = (25601349294263956245775142400 : ℤ) := by decide +kernel
theorem trg41 : rows41.all targetCheck = true := by decide +kernel

def rows42 : List (List ℕ) := [[4,4,4,2,2,2,2,2,2],[4,4,4,3,1,1,1,1,1,1,1,1,1],[4,4,4,3,2,1,1,1,1,1,1,1],[4,4,4,3,2,2,1,1,1,1,1],[4,4,4,3,2,2,2,1,1,1],[4,4,4,3,2,2,2,2,1],[4,4,4,3,3,1,1,1,1,1,1],[4,4,4,3,3,2,1,1,1,1],[4,4,4,3,3,2,2,1,1],[4,4,4,3,3,2,2,2],[4,4,4,3,3,3,1,1,1],[4,4,4,3,3,3,2,1],[4,4,4,3,3,3,3],[4,4,4,4,1,1,1,1,1,1,1,1],[4,4,4,4,2,1,1,1,1,1,1],[4,4,4,4,2,2,1,1,1,1]]
theorem src42 : rows42.all sourceCheck = true := by decide +kernel
theorem norm42 : (rows42.map (sourceTerm 24 X)).sum = (1896704185683539232000 : ℤ) := by decide +kernel
theorem pos42 : (rows42.map (finiteEnergyTerm 24 X true)).sum = (2535849307271072500003296000 : ℤ) := by decide +kernel
theorem neg42 : (rows42.map (finiteEnergyTerm 24 X false)).sum = (2885722948179000880894944000 : ℤ) := by decide +kernel
theorem trg42 : rows42.all targetCheck = true := by decide +kernel

def rows43 : List (List ℕ) := [[4,4,4,4,2,2,2,1,1],[4,4,4,4,2,2,2,2],[4,4,4,4,3,1,1,1,1,1],[4,4,4,4,3,2,1,1,1],[4,4,4,4,3,2,2,1],[4,4,4,4,3,3,1,1],[4,4,4,4,3,3,2],[4,4,4,4,4,1,1,1,1],[4,4,4,4,4,2,1,1],[4,4,4,4,4,2,2],[4,4,4,4,4,3,1],[4,4,4,4,4,4],[5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src43 : rows43.all sourceCheck = true := by decide +kernel
theorem norm43 : (rows43.map (sourceTerm 24 X)).sum = (35407170797779673899776 : ℤ) := by decide +kernel
theorem pos43 : (rows43.map (finiteEnergyTerm 24 X true)).sum = (15234227854580788721771785318760175360 : ℤ) := by decide +kernel
theorem neg43 : (rows43.map (finiteEnergyTerm 24 X false)).sum = (15234225815143349259253076314306545408 : ℤ) := by decide +kernel
theorem trg43 : rows43.all targetCheck = true := by decide +kernel

def rows44 : List (List ℕ) := [[5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,2,2,1,1,1,1,1,1,1],[5,2,2,2,2,2,2,2,1,1,1,1,1],[5,2,2,2,2,2,2,2,2,1,1,1],[5,2,2,2,2,2,2,2,2,2,1],[5,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,2,1,1,1,1,1,1,1,1],[5,3,2,2,2,2,2,1,1,1,1,1,1],[5,3,2,2,2,2,2,2,1,1,1,1],[5,3,2,2,2,2,2,2,2,1,1],[5,3,2,2,2,2,2,2,2,2],[5,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src44 : rows44.all sourceCheck = true := by
  simp only [rows44,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass16774480,by decide +kernel,pass16733520,by decide +kernel,pass16078160,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm44 : (rows44.map (sourceTerm 24 X)).sum = (12611622785269175635968 : ℤ) := by decide +kernel
theorem pos44 : (rows44.map (finiteEnergyTerm 24 X true)).sum = (978083897518383530765924887805952 : ℤ) := by decide +kernel
theorem neg44 : (rows44.map (finiteEnergyTerm 24 X false)).sum = (977204519662529177280998532956160 : ℤ) := by decide +kernel
theorem trg44 : rows44.all targetCheck = true := by decide +kernel

def rows45 : List (List ℕ) := [[5,3,3,2,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,2,1,1,1,1,1,1,1,1,1],[5,3,3,2,2,2,1,1,1,1,1,1,1],[5,3,3,2,2,2,2,1,1,1,1,1],[5,3,3,2,2,2,2,2,1,1,1],[5,3,3,2,2,2,2,2,2,1],[5,3,3,3,1,1,1,1,1,1,1,1,1,1],[5,3,3,3,2,1,1,1,1,1,1,1,1],[5,3,3,3,2,2,1,1,1,1,1,1],[5,3,3,3,2,2,2,1,1,1,1],[5,3,3,3,2,2,2,2,1,1],[5,3,3,3,2,2,2,2,2],[5,3,3,3,3,1,1,1,1,1,1,1],[5,3,3,3,3,2,1,1,1,1,1],[5,3,3,3,3,2,2,1,1,1],[5,3,3,3,3,2,2,2,1]]
theorem src45 : rows45.all sourceCheck = true := by decide +kernel
theorem norm45 : (rows45.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos45 : (rows45.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg45 : (rows45.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg45 : rows45.all targetCheck = true := by decide +kernel

def rows46 : List (List ℕ) := [[5,3,3,3,3,3,1,1,1,1],[5,3,3,3,3,3,2,1,1],[5,3,3,3,3,3,2,2],[5,3,3,3,3,3,3,1],[5,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,2,1,1,1,1,1,1,1,1,1],[5,4,2,2,2,2,1,1,1,1,1,1,1],[5,4,2,2,2,2,2,1,1,1,1,1],[5,4,2,2,2,2,2,2,1,1,1]]
theorem src46 : rows46.all sourceCheck = true := by decide +kernel
theorem norm46 : (rows46.map (sourceTerm 24 X)).sum = (1956692272430358650880 : ℤ) := by decide +kernel
theorem pos46 : (rows46.map (finiteEnergyTerm 24 X true)).sum = (70431657054801290093737672704 : ℤ) := by decide +kernel
theorem neg46 : (rows46.map (finiteEnergyTerm 24 X false)).sum = (75117950700810178505464479744 : ℤ) := by decide +kernel
theorem trg46 : rows46.all targetCheck = true := by decide +kernel

def rows47 : List (List ℕ) := [[5,4,2,2,2,2,2,2,2,1],[5,4,3,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,3,2,1,1,1,1,1,1,1,1,1,1],[5,4,3,2,2,1,1,1,1,1,1,1,1],[5,4,3,2,2,2,1,1,1,1,1,1],[5,4,3,2,2,2,2,1,1,1,1],[5,4,3,2,2,2,2,2,1,1],[5,4,3,2,2,2,2,2,2],[5,4,3,3,1,1,1,1,1,1,1,1,1],[5,4,3,3,2,1,1,1,1,1,1,1],[5,4,3,3,2,2,1,1,1,1,1],[5,4,3,3,2,2,2,1,1,1],[5,4,3,3,2,2,2,2,1],[5,4,3,3,3,1,1,1,1,1,1],[5,4,3,3,3,2,1,1,1,1],[5,4,3,3,3,2,2,1,1]]
theorem src47 : rows47.all sourceCheck = true := by decide +kernel
theorem norm47 : (rows47.map (sourceTerm 24 X)).sum = (8549169606918051471360 : ℤ) := by decide +kernel
theorem pos47 : (rows47.map (finiteEnergyTerm 24 X true)).sum = (19422013163184963433556213760 : ℤ) := by decide +kernel
theorem neg47 : (rows47.map (finiteEnergyTerm 24 X false)).sum = (26265760945939615638188851200 : ℤ) := by decide +kernel
theorem trg47 : rows47.all targetCheck = true := by decide +kernel

def rows48 : List (List ℕ) := [[5,4,3,3,3,2,2,2],[5,4,3,3,3,3,1,1,1],[5,4,3,3,3,3,2,1],[5,4,3,3,3,3,3],[5,4,4,1,1,1,1,1,1,1,1,1,1,1],[5,4,4,2,1,1,1,1,1,1,1,1,1],[5,4,4,2,2,1,1,1,1,1,1,1],[5,4,4,2,2,2,1,1,1,1,1],[5,4,4,2,2,2,2,1,1,1],[5,4,4,2,2,2,2,2,1],[5,4,4,3,1,1,1,1,1,1,1,1],[5,4,4,3,2,1,1,1,1,1,1],[5,4,4,3,2,2,1,1,1,1],[5,4,4,3,2,2,2,1,1],[5,4,4,3,2,2,2,2],[5,4,4,3,3,1,1,1,1,1]]
theorem src48 : rows48.all sourceCheck = true := by decide +kernel
theorem norm48 : (rows48.map (sourceTerm 24 X)).sum = (7722366714429783736320 : ℤ) := by decide +kernel
theorem pos48 : (rows48.map (finiteEnergyTerm 24 X true)).sum = (3256507064077912241968250880 : ℤ) := by decide +kernel
theorem neg48 : (rows48.map (finiteEnergyTerm 24 X false)).sum = (3300933651435619118784184320 : ℤ) := by decide +kernel
theorem trg48 : rows48.all targetCheck = true := by decide +kernel

def rows49 : List (List ℕ) := [[5,4,4,3,3,2,1,1,1],[5,4,4,3,3,2,2,1],[5,4,4,3,3,3,1,1],[5,4,4,3,3,3,2],[5,4,4,4,1,1,1,1,1,1,1],[5,4,4,4,2,1,1,1,1,1],[5,4,4,4,2,2,1,1,1],[5,4,4,4,2,2,2,1],[5,4,4,4,3,1,1,1,1],[5,4,4,4,3,2,1,1],[5,4,4,4,3,2,2],[5,4,4,4,3,3,1],[5,4,4,4,4,1,1,1],[5,4,4,4,4,2,1],[5,4,4,4,4,3],[5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src49 : rows49.all sourceCheck = true := by decide +kernel
theorem norm49 : (rows49.map (sourceTerm 24 X)).sum = (17046590030643070808064 : ℤ) := by decide +kernel
theorem pos49 : (rows49.map (finiteEnergyTerm 24 X true)).sum = (4055992455448953017962307334144 : ℤ) := by decide +kernel
theorem neg49 : (rows49.map (finiteEnergyTerm 24 X false)).sum = (4056112323322082365892715196416 : ℤ) := by decide +kernel
theorem trg49 : rows49.all targetCheck = true := by decide +kernel

def rows50 : List (List ℕ) := [[5,5,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,5,2,2,1,1,1,1,1,1,1,1,1,1],[5,5,2,2,2,1,1,1,1,1,1,1,1],[5,5,2,2,2,2,1,1,1,1,1,1],[5,5,2,2,2,2,2,1,1,1,1],[5,5,2,2,2,2,2,2,1,1],[5,5,2,2,2,2,2,2,2],[5,5,3,1,1,1,1,1,1,1,1,1,1,1],[5,5,3,2,1,1,1,1,1,1,1,1,1],[5,5,3,2,2,1,1,1,1,1,1,1],[5,5,3,2,2,2,1,1,1,1,1],[5,5,3,2,2,2,2,1,1,1],[5,5,3,2,2,2,2,2,1],[5,5,3,3,1,1,1,1,1,1,1,1],[5,5,3,3,2,1,1,1,1,1,1],[5,5,3,3,2,2,1,1,1,1]]
theorem src50 : rows50.all sourceCheck = true := by decide +kernel
theorem norm50 : (rows50.map (sourceTerm 24 X)).sum = (6687131936984255877120 : ℤ) := by decide +kernel
theorem pos50 : (rows50.map (finiteEnergyTerm 24 X true)).sum = (18219695834275117095587401728 : ℤ) := by decide +kernel
theorem neg50 : (rows50.map (finiteEnergyTerm 24 X false)).sum = (19124334642419020857956585472 : ℤ) := by decide +kernel
theorem trg50 : rows50.all targetCheck = true := by decide +kernel

def rows51 : List (List ℕ) := [[5,5,3,3,2,2,2,1,1],[5,5,3,3,2,2,2,2],[5,5,3,3,3,1,1,1,1,1],[5,5,3,3,3,2,1,1,1],[5,5,3,3,3,2,2,1],[5,5,3,3,3,3,1,1],[5,5,3,3,3,3,2],[5,5,4,1,1,1,1,1,1,1,1,1,1],[5,5,4,2,1,1,1,1,1,1,1,1],[5,5,4,2,2,1,1,1,1,1,1],[5,5,4,2,2,2,1,1,1,1],[5,5,4,2,2,2,2,1,1],[5,5,4,2,2,2,2,2],[5,5,4,3,1,1,1,1,1,1,1],[5,5,4,3,2,1,1,1,1,1],[5,5,4,3,2,2,1,1,1]]
theorem src51 : rows51.all sourceCheck = true := by decide +kernel
theorem norm51 : (rows51.map (sourceTerm 24 X)).sum = (8902326621297462312960 : ℤ) := by decide +kernel
theorem pos51 : (rows51.map (finiteEnergyTerm 24 X true)).sum = (612376383537900037584912384 : ℤ) := by decide +kernel
theorem neg51 : (rows51.map (finiteEnergyTerm 24 X false)).sum = (603025915899579252614037504 : ℤ) := by decide +kernel
theorem trg51 : rows51.all targetCheck = true := by decide +kernel

def rows52 : List (List ℕ) := [[5,5,4,3,2,2,2,1],[5,5,4,3,3,1,1,1,1],[5,5,4,3,3,2,1,1],[5,5,4,3,3,2,2],[5,5,4,3,3,3,1],[5,5,4,4,1,1,1,1,1,1],[5,5,4,4,2,1,1,1,1],[5,5,4,4,2,2,1,1],[5,5,4,4,2,2,2],[5,5,4,4,3,1,1,1],[5,5,4,4,3,2,1],[5,5,4,4,3,3],[5,5,4,4,4,1,1],[5,5,4,4,4,2],[5,5,5,1,1,1,1,1,1,1,1,1],[5,5,5,2,1,1,1,1,1,1,1]]
theorem src52 : rows52.all sourceCheck = true := by decide +kernel
theorem norm52 : (rows52.map (sourceTerm 24 X)).sum = (6186756920140016123904 : ℤ) := by decide +kernel
theorem pos52 : (rows52.map (finiteEnergyTerm 24 X true)).sum = (13607206794624958407180288 : ℤ) := by decide +kernel
theorem neg52 : (rows52.map (finiteEnergyTerm 24 X false)).sum = (14924720112156896167526400 : ℤ) := by decide +kernel
theorem trg52 : rows52.all targetCheck = true := by decide +kernel

def rows53 : List (List ℕ) := [[5,5,5,2,2,1,1,1,1,1],[5,5,5,2,2,2,1,1,1],[5,5,5,2,2,2,2,1],[5,5,5,3,1,1,1,1,1,1],[5,5,5,3,2,1,1,1,1],[5,5,5,3,2,2,1,1],[5,5,5,3,2,2,2],[5,5,5,3,3,1,1,1],[5,5,5,3,3,2,1],[5,5,5,3,3,3],[5,5,5,4,1,1,1,1,1],[5,5,5,4,2,1,1,1],[5,5,5,4,2,2,1],[5,5,5,4,3,1,1],[5,5,5,4,3,2],[5,5,5,4,4,1]]
theorem src53 : rows53.all sourceCheck = true := by decide +kernel
theorem norm53 : (rows53.map (sourceTerm 24 X)).sum = (6747376368848978903040 : ℤ) := by decide +kernel
theorem pos53 : (rows53.map (finiteEnergyTerm 24 X true)).sum = (5609582578540521088155648 : ℤ) := by decide +kernel
theorem neg53 : (rows53.map (finiteEnergyTerm 24 X false)).sum = (7623185821525576364654592 : ℤ) := by decide +kernel
theorem trg53 : rows53.all targetCheck = true := by decide +kernel

def rows54 : List (List ℕ) := [[5,5,5,5,1,1,1,1],[5,5,5,5,2,1,1],[5,5,5,5,2,2],[5,5,5,5,3,1],[5,5,5,5,4],[6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,2,2,1,1,1,1,1,1,1,1],[6,2,2,2,2,2,2,1,1,1,1,1,1],[6,2,2,2,2,2,2,2,1,1,1,1],[6,2,2,2,2,2,2,2,2,1,1],[6,2,2,2,2,2,2,2,2,2],[6,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src54 : rows54.all sourceCheck = true := by decide +kernel
theorem norm54 : (rows54.map (sourceTerm 24 X)).sum = (1489076164159774654464 : ℤ) := by decide +kernel
theorem pos54 : (rows54.map (finiteEnergyTerm 24 X true)).sum = (147418540251817690791936 : ℤ) := by decide +kernel
theorem neg54 : (rows54.map (finiteEnergyTerm 24 X false)).sum = (183156368191652282499072 : ℤ) := by decide +kernel
theorem trg54 : rows54.all targetCheck = true := by decide +kernel

def rows55 : List (List ℕ) := [[6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,2,2,1,1,1,1,1,1,1,1,1,1,1],[6,3,2,2,2,1,1,1,1,1,1,1,1,1],[6,3,2,2,2,2,1,1,1,1,1,1,1],[6,3,2,2,2,2,2,1,1,1,1,1],[6,3,2,2,2,2,2,2,1,1,1],[6,3,2,2,2,2,2,2,2,1],[6,3,3,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,3,2,1,1,1,1,1,1,1,1,1,1],[6,3,3,2,2,1,1,1,1,1,1,1,1],[6,3,3,2,2,2,1,1,1,1,1,1],[6,3,3,2,2,2,2,1,1,1,1],[6,3,3,2,2,2,2,2,1,1],[6,3,3,2,2,2,2,2,2],[6,3,3,3,1,1,1,1,1,1,1,1,1],[6,3,3,3,2,1,1,1,1,1,1,1]]
theorem src55 : rows55.all sourceCheck = true := by decide +kernel
theorem norm55 : (rows55.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos55 : (rows55.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg55 : (rows55.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg55 : rows55.all targetCheck = true := by decide +kernel

def rows56 : List (List ℕ) := [[6,3,3,3,2,2,1,1,1,1,1],[6,3,3,3,2,2,2,1,1,1],[6,3,3,3,2,2,2,2,1],[6,3,3,3,3,1,1,1,1,1,1],[6,3,3,3,3,2,1,1,1,1],[6,3,3,3,3,2,2,1,1],[6,3,3,3,3,2,2,2],[6,3,3,3,3,3,1,1,1],[6,3,3,3,3,3,2,1],[6,3,3,3,3,3,3],[6,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,2,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,2,2,1,1,1,1,1,1,1,1,1,1],[6,4,2,2,2,1,1,1,1,1,1,1,1],[6,4,2,2,2,2,1,1,1,1,1,1],[6,4,2,2,2,2,2,1,1,1,1]]
theorem src56 : rows56.all sourceCheck = true := by decide +kernel
theorem norm56 : (rows56.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos56 : (rows56.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg56 : (rows56.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg56 : rows56.all targetCheck = true := by decide +kernel

def rows57 : List (List ℕ) := [[6,4,2,2,2,2,2,2,1,1],[6,4,2,2,2,2,2,2,2],[6,4,3,1,1,1,1,1,1,1,1,1,1,1],[6,4,3,2,1,1,1,1,1,1,1,1,1],[6,4,3,2,2,1,1,1,1,1,1,1],[6,4,3,2,2,2,1,1,1,1,1],[6,4,3,2,2,2,2,1,1,1],[6,4,3,2,2,2,2,2,1],[6,4,3,3,1,1,1,1,1,1,1,1],[6,4,3,3,2,1,1,1,1,1,1],[6,4,3,3,2,2,1,1,1,1],[6,4,3,3,2,2,2,1,1],[6,4,3,3,2,2,2,2],[6,4,3,3,3,1,1,1,1,1],[6,4,3,3,3,2,1,1,1],[6,4,3,3,3,2,2,1]]
theorem src57 : rows57.all sourceCheck = true := by decide +kernel
theorem norm57 : (rows57.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos57 : (rows57.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg57 : (rows57.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg57 : rows57.all targetCheck = true := by decide +kernel

def rows58 : List (List ℕ) := [[6,4,3,3,3,3,1,1],[6,4,3,3,3,3,2],[6,4,4,1,1,1,1,1,1,1,1,1,1],[6,4,4,2,1,1,1,1,1,1,1,1],[6,4,4,2,2,1,1,1,1,1,1],[6,4,4,2,2,2,1,1,1,1],[6,4,4,2,2,2,2,1,1],[6,4,4,2,2,2,2,2],[6,4,4,3,1,1,1,1,1,1,1],[6,4,4,3,2,1,1,1,1,1],[6,4,4,3,2,2,1,1,1],[6,4,4,3,2,2,2,1],[6,4,4,3,3,1,1,1,1],[6,4,4,3,3,2,1,1],[6,4,4,3,3,2,2],[6,4,4,3,3,3,1]]
theorem src58 : rows58.all sourceCheck = true := by decide +kernel
theorem norm58 : (rows58.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos58 : (rows58.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg58 : (rows58.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg58 : rows58.all targetCheck = true := by decide +kernel

def rows59 : List (List ℕ) := [[6,4,4,4,1,1,1,1,1,1],[6,4,4,4,2,1,1,1,1],[6,4,4,4,2,2,1,1],[6,4,4,4,2,2,2],[6,4,4,4,3,1,1,1],[6,4,4,4,3,2,1],[6,4,4,4,3,3],[6,4,4,4,4,1,1],[6,4,4,4,4,2],[6,5,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,5,2,1,1,1,1,1,1,1,1,1,1,1],[6,5,2,2,1,1,1,1,1,1,1,1,1],[6,5,2,2,2,1,1,1,1,1,1,1],[6,5,2,2,2,2,1,1,1,1,1],[6,5,2,2,2,2,2,1,1,1],[6,5,2,2,2,2,2,2,1]]
theorem src59 : rows59.all sourceCheck = true := by decide +kernel
theorem norm59 : (rows59.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos59 : (rows59.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg59 : (rows59.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg59 : rows59.all targetCheck = true := by decide +kernel

def rows60 : List (List ℕ) := [[6,5,3,1,1,1,1,1,1,1,1,1,1],[6,5,3,2,1,1,1,1,1,1,1,1],[6,5,3,2,2,1,1,1,1,1,1],[6,5,3,2,2,2,1,1,1,1],[6,5,3,2,2,2,2,1,1],[6,5,3,2,2,2,2,2],[6,5,3,3,1,1,1,1,1,1,1],[6,5,3,3,2,1,1,1,1,1],[6,5,3,3,2,2,1,1,1],[6,5,3,3,2,2,2,1],[6,5,3,3,3,1,1,1,1],[6,5,3,3,3,2,1,1],[6,5,3,3,3,2,2],[6,5,3,3,3,3,1],[6,5,4,1,1,1,1,1,1,1,1,1],[6,5,4,2,1,1,1,1,1,1,1]]
theorem src60 : rows60.all sourceCheck = true := by decide +kernel
theorem norm60 : (rows60.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos60 : (rows60.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg60 : (rows60.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg60 : rows60.all targetCheck = true := by decide +kernel

def rows61 : List (List ℕ) := [[6,5,4,2,2,1,1,1,1,1],[6,5,4,2,2,2,1,1,1],[6,5,4,2,2,2,2,1],[6,5,4,3,1,1,1,1,1,1],[6,5,4,3,2,1,1,1,1],[6,5,4,3,2,2,1,1],[6,5,4,3,2,2,2],[6,5,4,3,3,1,1,1],[6,5,4,3,3,2,1],[6,5,4,3,3,3],[6,5,4,4,1,1,1,1,1],[6,5,4,4,2,1,1,1],[6,5,4,4,2,2,1],[6,5,4,4,3,1,1],[6,5,4,4,3,2],[6,5,4,4,4,1]]
theorem src61 : rows61.all sourceCheck = true := by decide +kernel
theorem norm61 : (rows61.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos61 : (rows61.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg61 : (rows61.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg61 : rows61.all targetCheck = true := by decide +kernel

def rows62 : List (List ℕ) := [[6,5,5,1,1,1,1,1,1,1,1],[6,5,5,2,1,1,1,1,1,1],[6,5,5,2,2,1,1,1,1],[6,5,5,2,2,2,1,1],[6,5,5,2,2,2,2],[6,5,5,3,1,1,1,1,1],[6,5,5,3,2,1,1,1],[6,5,5,3,2,2,1],[6,5,5,3,3,1,1],[6,5,5,3,3,2],[6,5,5,4,1,1,1,1],[6,5,5,4,2,1,1],[6,5,5,4,2,2],[6,5,5,4,3,1],[6,5,5,4,4],[6,5,5,5,1,1,1]]
theorem src62 : rows62.all sourceCheck = true := by decide +kernel
theorem norm62 : (rows62.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos62 : (rows62.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg62 : (rows62.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg62 : rows62.all targetCheck = true := by decide +kernel

def rows63 : List (List ℕ) := [[6,5,5,5,2,1],[6,5,5,5,3],[6,6,1,1,1,1,1,1,1,1,1,1,1,1],[6,6,2,1,1,1,1,1,1,1,1,1,1],[6,6,2,2,1,1,1,1,1,1,1,1],[6,6,2,2,2,1,1,1,1,1,1],[6,6,2,2,2,2,1,1,1,1],[6,6,2,2,2,2,2,1,1],[6,6,2,2,2,2,2,2],[6,6,3,1,1,1,1,1,1,1,1,1],[6,6,3,2,1,1,1,1,1,1,1],[6,6,3,2,2,1,1,1,1,1],[6,6,3,2,2,2,1,1,1],[6,6,3,2,2,2,2,1],[6,6,3,3,1,1,1,1,1,1],[6,6,3,3,2,1,1,1,1]]
theorem src63 : rows63.all sourceCheck = true := by decide +kernel
theorem norm63 : (rows63.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos63 : (rows63.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg63 : (rows63.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg63 : rows63.all targetCheck = true := by decide +kernel

def rows64 : List (List ℕ) := [[6,6,3,3,2,2,1,1],[6,6,3,3,2,2,2],[6,6,3,3,3,1,1,1],[6,6,3,3,3,2,1],[6,6,3,3,3,3],[6,6,4,1,1,1,1,1,1,1,1],[6,6,4,2,1,1,1,1,1,1],[6,6,4,2,2,1,1,1,1],[6,6,4,2,2,2,1,1],[6,6,4,2,2,2,2],[6,6,4,3,1,1,1,1,1],[6,6,4,3,2,1,1,1],[6,6,4,3,2,2,1],[6,6,4,3,3,1,1],[6,6,4,3,3,2],[6,6,4,4,1,1,1,1]]
theorem src64 : rows64.all sourceCheck = true := by decide +kernel
theorem norm64 : (rows64.map (sourceTerm 24 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos64 : (rows64.map (finiteEnergyTerm 24 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg64 : (rows64.map (finiteEnergyTerm 24 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg64 : rows64.all targetCheck = true := by decide +kernel


#print axioms trg64
end
end KiwiLean.S0047.FiniteAtlas24
