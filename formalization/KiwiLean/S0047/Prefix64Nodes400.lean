import KiwiLean.S0047.HookData
import KiwiLean.S0047.NodeRows
import KiwiLean.S0047.Prefix64Nodes048
import KiwiLean.S0047.Prefix64Nodes064
import KiwiLean.S0047.Prefix64Nodes080
import KiwiLean.S0047.Prefix64Nodes112
import KiwiLean.S0047.Prefix64Nodes128
import KiwiLean.S0047.Prefix64Nodes144
import KiwiLean.S0047.Prefix64Nodes160
import KiwiLean.S0047.Prefix64Nodes176
import KiwiLean.S0047.Prefix64Nodes192
namespace KiwiLean.S0047
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
attribute [local irreducible] mnWithIdentity
theorem src64node_400 : mnWithIdentity hookRowDimension [11,10,8,7,6,6,4,3,2,2,1,1,1] [2] = (-762374038158700659547260251546700000000) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,6,4,3,2,2,1,1,1],560528097163365038701452445816830000000),([11,10,8,7,5,5,4,3,2,2,1,1,1],1595184808103803010465734765464562500000),([11,10,8,7,6,4,4,3,2,2,1,1,1],1586521466761090502970879535333350000000),([11,10,8,7,6,6,4,3,1,1,1,1,1],425106393016753737334504901134192500000),([11,10,8,7,6,6,4,3,2,2,1],889132400962599453419352566098125000000)])
  · intro w hw
    have he : sparseLower [11,10,8,7,6,6,4,3,2,2,1,1,1] ([11,10,8,7,6,6,4,3,2,2,1,1,1].sum - 2) = {[11,8,8,7,6,6,4,3,2,2,1,1,1],[11,10,8,7,5,5,4,3,2,2,1,1,1],[11,10,8,7,6,4,4,3,2,2,1,1,1],[11,10,8,7,6,6,4,3,1,1,1,1,1],[11,10,8,7,6,6,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_83.trans (by decide)
    · exact src64node_114.trans (by decide)
    · exact src64node_125.trans (by decide)
    · exact src64node_136.trans (by decide)
    · exact src64node_139.trans (by decide)
  · decide
theorem src64node_401 : mnWithIdentity hookRowDimension [13,7,6,6,6,6,4,3,2,2,1,1,1] [2] = (-35892554635606317973200149953680000) := by
  apply mnWithIdentity_node (V := [([11,7,6,6,6,6,4,3,2,2,1,1,1],46327644417802280796393710580000000),([13,7,6,6,5,5,4,3,2,2,1,1,1],118096886895047647463473633886850000),([13,7,6,6,6,4,4,3,2,2,1,1,1],80980722442318386832096206093840000),([13,7,6,6,6,6,4,3,1,1,1,1,1],14876519355547355475734272678170000),([13,7,6,6,6,6,4,3,2,2,1],30227515245131982662482160062500000)])
  · intro w hw
    have he : sparseLower [13,7,6,6,6,6,4,3,2,2,1,1,1] ([13,7,6,6,6,6,4,3,2,2,1,1,1].sum - 2) = {[11,7,6,6,6,6,4,3,2,2,1,1,1],[13,7,6,6,5,5,4,3,2,2,1,1,1],[13,7,6,6,6,4,4,3,2,2,1,1,1],[13,7,6,6,6,6,4,3,1,1,1,1,1],[13,7,6,6,6,6,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_60.trans (by decide)
    · exact src64node_142.trans (by decide)
    · exact src64node_143.trans (by decide)
    · exact src64node_144.trans (by decide)
    · exact src64node_145.trans (by decide)
  · decide
theorem src64node_402 : mnWithIdentity hookRowDimension [13,7,7,7,5,5,4,3,2,2,1,1,1] [2] = (-84645008525681209765675219944240000) := by
  apply mnWithIdentity_node (V := [([11,7,7,7,5,5,4,3,2,2,1,1,1],129466724996771174039318585043750000),([13,7,6,6,5,5,4,3,2,2,1,1,1],118096886895047647463473633886850000),([13,7,7,5,5,5,4,3,2,2,1,1,1],94587438098539002658786277524992000),([13,7,7,7,4,4,4,3,2,2,1,1,1],58353755877552955217245795567620000),([13,7,7,7,5,5,4,3,1,1,1,1,1],44226004454566450269912602956512000),([13,7,7,7,5,5,4,3,2,2,1],88022524393824333513148050102000000)])
  · intro w hw
    have he : sparseLower [13,7,7,7,5,5,4,3,2,2,1,1,1] ([13,7,7,7,5,5,4,3,2,2,1,1,1].sum - 2) = {[11,7,7,7,5,5,4,3,2,2,1,1,1],[13,7,6,6,5,5,4,3,2,2,1,1,1],[13,7,7,5,5,5,4,3,2,2,1,1,1],[13,7,7,7,4,4,4,3,2,2,1,1,1],[13,7,7,7,5,5,4,3,1,1,1,1,1],[13,7,7,7,5,5,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_61.trans (by decide)
    · exact src64node_142.trans (by decide)
    · exact src64node_147.trans (by decide)
    · exact src64node_148.trans (by decide)
    · exact src64node_150.trans (by decide)
    · exact src64node_151.trans (by decide)
  · decide
theorem src64node_403 : mnWithIdentity hookRowDimension [13,7,7,7,6,4,4,3,2,2,1,1,1] [2] = (-72552864450583894084864474237920000) := by
  apply mnWithIdentity_node (V := [([11,7,7,7,6,4,4,3,2,2,1,1,1],119198303931451280119662405927600000),([13,7,6,6,6,4,4,3,2,2,1,1,1],80980722442318386832096206093840000),([13,7,7,7,4,4,4,3,2,2,1,1,1],58353755877552955217245795567620000),([13,7,7,7,6,3,3,3,2,2,1,1,1],45401970287298721276217413211996160),([13,7,7,7,6,4,4,3,1,1,1,1,1],41793574209565295505067409793903840),([13,7,7,7,6,4,4,3,2,2,1],81928657320405725808391646633400000)])
  · intro w hw
    have he : sparseLower [13,7,7,7,6,4,4,3,2,2,1,1,1] ([13,7,7,7,6,4,4,3,2,2,1,1,1].sum - 2) = {[11,7,7,7,6,4,4,3,2,2,1,1,1],[13,7,6,6,6,4,4,3,2,2,1,1,1],[13,7,7,7,4,4,4,3,2,2,1,1,1],[13,7,7,7,6,3,3,3,2,2,1,1,1],[13,7,7,7,6,4,4,3,1,1,1,1,1],[13,7,7,7,6,4,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_62.trans (by decide)
    · exact src64node_143.trans (by decide)
    · exact src64node_148.trans (by decide)
    · exact src64node_153.trans (by decide)
    · exact src64node_154.trans (by decide)
    · exact src64node_155.trans (by decide)
  · decide
theorem src64node_404 : mnWithIdentity hookRowDimension [13,7,7,7,6,6,4,3,1,1,1,1,1] [2] = (-7560772190113479488843771525846400) := by
  apply mnWithIdentity_node (V := [([11,7,7,7,6,6,4,3,1,1,1,1,1],27754507042862430420019432752750000),([13,7,6,6,6,6,4,3,1,1,1,1,1],14876519355547355475734272678170000),([13,7,7,7,5,5,4,3,1,1,1,1,1],44226004454566450269912602956512000),([13,7,7,7,6,4,4,3,1,1,1,1,1],41793574209565295505067409793903840),([13,7,7,7,6,6,4,1,1,1,1,1,1],7010598353185831961768865275381760),([13,7,7,7,6,6,4,3,1,1,1],25016927985613231630052603713200000)])
  · intro w hw
    have he : sparseLower [13,7,7,7,6,6,4,3,1,1,1,1,1] ([13,7,7,7,6,6,4,3,1,1,1,1,1].sum - 2) = {[11,7,7,7,6,6,4,3,1,1,1,1,1],[13,7,6,6,6,6,4,3,1,1,1,1,1],[13,7,7,7,5,5,4,3,1,1,1,1,1],[13,7,7,7,6,4,4,3,1,1,1,1,1],[13,7,7,7,6,6,4,1,1,1,1,1,1],[13,7,7,7,6,6,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_63.trans (by decide)
    · exact src64node_144.trans (by decide)
    · exact src64node_150.trans (by decide)
    · exact src64node_154.trans (by decide)
    · exact src64node_158.trans (by decide)
    · exact src64node_159.trans (by decide)
  · decide
theorem src64node_405 : mnWithIdentity hookRowDimension [13,7,7,7,6,6,4,3,2,2,1] [2] = (-4256034146514583158877488136800000) := by
  apply mnWithIdentity_node (V := [([11,7,7,7,6,6,4,3,2,2,1],57082276157649238838413679107500000),([13,7,6,6,6,6,4,3,2,2,1],30227515245131982662482160062500000),([13,7,7,7,5,5,4,3,2,2,1],88022524393824333513148050102000000),([13,7,7,7,6,4,4,3,2,2,1],81928657320405725808391646633400000),([13,7,7,7,6,6,4,3,1,1,1],25016927985613231630052603713200000)])
  · intro w hw
    have he : sparseLower [13,7,7,7,6,6,4,3,2,2,1] ([13,7,7,7,6,6,4,3,2,2,1].sum - 2) = {[11,7,7,7,6,6,4,3,2,2,1],[13,7,6,6,6,6,4,3,2,2,1],[13,7,7,7,5,5,4,3,2,2,1],[13,7,7,7,6,4,4,3,2,2,1],[13,7,7,7,6,6,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_64.trans (by decide)
    · exact src64node_145.trans (by decide)
    · exact src64node_151.trans (by decide)
    · exact src64node_155.trans (by decide)
    · exact src64node_159.trans (by decide)
  · decide
theorem src64node_406 : mnWithIdentity hookRowDimension [13,7,7,7,6,6,4,3,2,2,1,1,1] [2] = (-2233614788241213877071053096411596800) := by
  apply mnWithIdentity_node (V := [([11,7,7,7,6,6,4,3,2,2,1,1,1],3430488699565651513795222423206000000),([13,7,6,6,6,6,4,3,2,2,1,1,1],1797890691292643745748480238588880000),([13,7,7,7,5,5,4,3,2,2,1,1,1],5182155521961149620098560687697360000),([13,7,7,7,6,4,4,3,2,2,1,1,1],4797195397472607076891239036611270400),([13,7,7,7,6,6,4,3,1,1,1,1,1],1136177857296143781368977666565827200),([13,7,7,7,6,6,4,3,2,2,1],2345074814729535320541495963376800000)])
  · intro w hw
    have he : sparseLower [13,7,7,7,6,6,4,3,2,2,1,1,1] ([13,7,7,7,6,6,4,3,2,2,1,1,1].sum - 2) = {[11,7,7,7,6,6,4,3,2,2,1,1,1],[13,7,6,6,6,6,4,3,2,2,1,1,1],[13,7,7,7,5,5,4,3,2,2,1,1,1],[13,7,7,7,6,4,4,3,2,2,1,1,1],[13,7,7,7,6,6,4,3,1,1,1,1,1],[13,7,7,7,6,6,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_65.trans (by decide)
    · exact src64node_146.trans (by decide)
    · exact src64node_152.trans (by decide)
    · exact src64node_156.trans (by decide)
    · exact src64node_160.trans (by decide)
    · exact src64node_162.trans (by decide)
  · decide
theorem src64node_407 : mnWithIdentity hookRowDimension [13,8,6,6,6,6,4,3,2,2,1,1,1] [2] = (-392485084940355087036943639743490800) := by
  apply mnWithIdentity_node (V := [([11,8,6,6,6,6,4,3,2,2,1,1,1],577891036467665650654215145774920000),([13,6,6,6,6,6,4,3,2,2,1,1,1],69985609246947848601861577457193600),([13,8,6,6,5,5,4,3,2,2,1,1,1],1473140567128824354459370109104566900),([13,8,6,6,6,4,4,3,2,2,1,1,1],1030768909944366895248538851851592000),([13,8,6,6,6,6,4,3,1,1,1,1,1],196639794580441060813043625175129500),([13,8,6,6,6,6,4,3,2,2,1],401350278890070066269145480547500000)])
  · intro w hw
    have he : sparseLower [13,8,6,6,6,6,4,3,2,2,1,1,1] ([13,8,6,6,6,6,4,3,2,2,1,1,1].sum - 2) = {[11,8,6,6,6,6,4,3,2,2,1,1,1],[13,6,6,6,6,6,4,3,2,2,1,1,1],[13,8,6,6,5,5,4,3,2,2,1,1,1],[13,8,6,6,6,4,4,3,2,2,1,1,1],[13,8,6,6,6,6,4,3,1,1,1,1,1],[13,8,6,6,6,6,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_66.trans (by decide)
    · exact src64node_141.trans (by decide)
    · exact src64node_166.trans (by decide)
    · exact src64node_167.trans (by decide)
    · exact src64node_169.trans (by decide)
    · exact src64node_171.trans (by decide)
  · decide
theorem src64node_408 : mnWithIdentity hookRowDimension [13,8,8,5,5,5,4,3,2,2,1,1,1] [2] = (-96267609696341998100751560086291200) := by
  apply mnWithIdentity_node (V := [([11,8,8,5,5,5,4,3,2,2,1,1,1],177020367617497136095693862532000000),([13,7,7,5,5,5,4,3,2,2,1,1,1],94587438098539002658786277524992000),([13,8,6,5,5,5,4,3,2,2,1,1,1],153168643284715571978160071494438320),([13,8,8,5,4,4,4,3,2,2,1,1,1],136524973751175924579247667031467520),([13,8,8,5,5,5,4,3,1,1,1,1,1],65769875045577782103246258156120000),([13,8,8,5,5,5,4,3,2,2,1],129574333703261996833325291400150000)])
  · intro w hw
    have he : sparseLower [13,8,8,5,5,5,4,3,2,2,1,1,1] ([13,8,8,5,5,5,4,3,2,2,1,1,1].sum - 2) = {[11,8,8,5,5,5,4,3,2,2,1,1,1],[13,7,7,5,5,5,4,3,2,2,1,1,1],[13,8,6,5,5,5,4,3,2,2,1,1,1],[13,8,8,5,4,4,4,3,2,2,1,1,1],[13,8,8,5,5,5,4,3,1,1,1,1,1],[13,8,8,5,5,5,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_67.trans (by decide)
    · exact src64node_147.trans (by decide)
    · exact src64node_164.trans (by decide)
    · exact src64node_173.trans (by decide)
    · exact src64node_175.trans (by decide)
    · exact src64node_176.trans (by decide)
  · decide
theorem src64node_409 : mnWithIdentity hookRowDimension [13,8,8,7,4,4,4,3,2,2,1,1,1] [2] = (-67874631836522121594796425370758000) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,4,4,4,3,2,2,1,1,1],170851476018705569231753015807400000),([13,7,7,7,4,4,4,3,2,2,1,1,1],58353755877552955217245795567620000),([13,8,8,5,4,4,4,3,2,2,1,1,1],136524973751175924579247667031467520),([13,8,8,7,4,3,3,3,2,2,1,1,1],119459352032278934006841708652534080),([13,8,8,7,4,4,4,3,1,1,1,1,1],67863639993309729348384312589321440),([13,8,8,7,4,4,4,3,2,2,1],129574333703261996833325291400150000)])
  · intro w hw
    have he : sparseLower [13,8,8,7,4,4,4,3,2,2,1,1,1] ([13,8,8,7,4,4,4,3,2,2,1,1,1].sum - 2) = {[11,8,8,7,4,4,4,3,2,2,1,1,1],[13,7,7,7,4,4,4,3,2,2,1,1,1],[13,8,8,5,4,4,4,3,2,2,1,1,1],[13,8,8,7,4,3,3,3,2,2,1,1,1],[13,8,8,7,4,4,4,3,1,1,1,1,1],[13,8,8,7,4,4,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_68.trans (by decide)
    · exact src64node_148.trans (by decide)
    · exact src64node_173.trans (by decide)
    · exact src64node_178.trans (by decide)
    · exact src64node_179.trans (by decide)
    · exact src64node_180.trans (by decide)
  · decide
theorem src64node_410 : mnWithIdentity hookRowDimension [13,8,8,7,5,4,4,3,2,2,1,1,1] [2] = (-981112598820395840465780958444600000) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,5,4,4,3,2,2,1,1,1],2432201331934619741810669805450000000),([13,7,7,7,5,4,4,3,2,2,1,1,1],787257771602489573345091206474400000),([13,8,8,5,5,4,4,3,2,2,1,1,1],1315625275370587946072209132847616000),([13,8,8,7,5,3,3,3,2,2,1,1,1],1151172115949264452813182991241664000),([13,8,8,7,5,4,4,3,1,1,1,1,1],945919652967971924892797884388652000),([13,8,8,7,5,4,4,3,2,2,1],1844589665605877577297587814637500000)])
  · intro w hw
    have he : sparseLower [13,8,8,7,5,4,4,3,2,2,1,1,1] ([13,8,8,7,5,4,4,3,2,2,1,1,1].sum - 2) = {[11,8,8,7,5,4,4,3,2,2,1,1,1],[13,7,7,7,5,4,4,3,2,2,1,1,1],[13,8,8,5,5,4,4,3,2,2,1,1,1],[13,8,8,7,5,3,3,3,2,2,1,1,1],[13,8,8,7,5,4,4,3,1,1,1,1,1],[13,8,8,7,5,4,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_69.trans (by decide)
    · exact src64node_149.trans (by decide)
    · exact src64node_174.trans (by decide)
    · exact src64node_182.trans (by decide)
    · exact src64node_184.trans (by decide)
    · exact src64node_186.trans (by decide)
  · decide
theorem src64node_411 : mnWithIdentity hookRowDimension [13,8,8,7,5,5,4,3,1,1,1,1,1] [2] = (-3766820116246727520458649330759600) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,5,5,4,3,1,1,1,1,1],139824062996512867962464071847250000),([13,7,7,7,5,5,4,3,1,1,1,1,1],44226004454566450269912602956512000),([13,8,8,5,5,5,4,3,1,1,1,1,1],65769875045577782103246258156120000),([13,8,8,7,4,4,4,3,1,1,1,1,1],67863639993309729348384312589321440),([13,8,8,7,5,5,4,1,1,1,1,1,1],41793574209565295505067409793903840),([13,8,8,7,5,5,4,3,1,1,1],139064687920026493472939473582200000)])
  · intro w hw
    have he : sparseLower [13,8,8,7,5,5,4,3,1,1,1,1,1] ([13,8,8,7,5,5,4,3,1,1,1,1,1].sum - 2) = {[11,8,8,7,5,5,4,3,1,1,1,1,1],[13,7,7,7,5,5,4,3,1,1,1,1,1],[13,8,8,5,5,5,4,3,1,1,1,1,1],[13,8,8,7,4,4,4,3,1,1,1,1,1],[13,8,8,7,5,5,4,1,1,1,1,1,1],[13,8,8,7,5,5,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_70.trans (by decide)
    · exact src64node_150.trans (by decide)
    · exact src64node_175.trans (by decide)
    · exact src64node_179.trans (by decide)
    · exact src64node_189.trans (by decide)
    · exact src64node_190.trans (by decide)
  · decide
theorem src64node_412 : mnWithIdentity hookRowDimension [13,8,8,7,5,5,4,3,2,2,1] [2] = 53007681969516271431814891936425000 := by
  apply mnWithIdentity_node (V := [([11,8,8,7,5,5,4,3,2,2,1],280094894283367098417902415620625000),([13,7,7,7,5,5,4,3,2,2,1],88022524393824333513148050102000000),([13,8,8,5,5,5,4,3,2,2,1],129574333703261996833325291400150000),([13,8,8,7,4,4,4,3,2,2,1],129574333703261996833325291400150000),([13,8,8,7,5,5,4,3,1,1,1],139064687920026493472939473582200000)])
  · intro w hw
    have he : sparseLower [13,8,8,7,5,5,4,3,2,2,1] ([13,8,8,7,5,5,4,3,2,2,1].sum - 2) = {[11,8,8,7,5,5,4,3,2,2,1],[13,7,7,7,5,5,4,3,2,2,1],[13,8,8,5,5,5,4,3,2,2,1],[13,8,8,7,4,4,4,3,2,2,1],[13,8,8,7,5,5,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_71.trans (by decide)
    · exact src64node_151.trans (by decide)
    · exact src64node_176.trans (by decide)
    · exact src64node_180.trans (by decide)
    · exact src64node_190.trans (by decide)
  · decide
theorem src64node_413 : mnWithIdentity hookRowDimension [13,8,8,7,5,5,4,3,2,2,1,1,1] [2] = (-7233198128547878311842833128301788800) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,5,5,4,3,2,2,1,1,1],16595044810086129088359856230907875000),([13,7,7,7,5,5,4,3,2,2,1,1,1],5182155521961149620098560687697360000),([13,8,8,5,5,5,4,3,2,2,1,1,1],7577636134669205850502015658220921600),([13,8,8,7,4,4,4,3,2,2,1,1,1],7479784428384737799746566075857531600),([13,8,8,7,5,5,4,3,1,1,1,1,1],6226553652155840591318147343745618800),([13,8,8,7,5,5,4,3,2,2,1],12517385470801485239541430910130075000)])
  · intro w hw
    have he : sparseLower [13,8,8,7,5,5,4,3,2,2,1,1,1] ([13,8,8,7,5,5,4,3,2,2,1,1,1].sum - 2) = {[11,8,8,7,5,5,4,3,2,2,1,1,1],[13,7,7,7,5,5,4,3,2,2,1,1,1],[13,8,8,5,5,5,4,3,2,2,1,1,1],[13,8,8,7,4,4,4,3,2,2,1,1,1],[13,8,8,7,5,5,4,3,1,1,1,1,1],[13,8,8,7,5,5,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_72.trans (by decide)
    · exact src64node_152.trans (by decide)
    · exact src64node_177.trans (by decide)
    · exact src64node_181.trans (by decide)
    · exact src64node_191.trans (by decide)
    · exact src64node_193.trans (by decide)
  · decide
theorem src64node_414 : mnWithIdentity hookRowDimension [13,8,8,7,6,3,3,3,2,2,1,1,1] [2] = (-35363611725186856445174042480678400) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,3,3,3,2,2,1,1,1],146444122301747630770074013549200000),([13,7,7,7,6,3,3,3,2,2,1,1,1],45401970287298721276217413211996160),([13,8,8,7,4,3,3,3,2,2,1,1,1],119459352032278934006841708652534080),([13,8,8,7,6,3,2,2,2,2,1,1,1],75021376302717831172976361548296320),([13,8,8,7,6,3,3,3,1,1,1,1,1],65769875045577782103246258156120000),([13,8,8,7,6,3,3,3,2,2,1],115073864423619086669649731766000000)])
  · intro w hw
    have he : sparseLower [13,8,8,7,6,3,3,3,2,2,1,1,1] ([13,8,8,7,6,3,3,3,2,2,1,1,1].sum - 2) = {[11,8,8,7,6,3,3,3,2,2,1,1,1],[13,7,7,7,6,3,3,3,2,2,1,1,1],[13,8,8,7,4,3,3,3,2,2,1,1,1],[13,8,8,7,6,3,2,2,2,2,1,1,1],[13,8,8,7,6,3,3,3,1,1,1,1,1],[13,8,8,7,6,3,3,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_73.trans (by decide)
    · exact src64node_153.trans (by decide)
    · exact src64node_178.trans (by decide)
    · exact src64node_195.trans (by decide)
    · exact src64node_196.trans (by decide)
    · exact src64node_197.trans (by decide)
  · decide
theorem src64node_415 : mnWithIdentity hookRowDimension [13,8,8,7,6,4,4,3,1,1,1,1,1] [2] = 3766820116246727520458649330759600 := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,4,4,3,1,1,1,1,1],139064687920026493472939473582200000),([13,7,7,7,6,4,4,3,1,1,1,1,1],41793574209565295505067409793903840),([13,8,8,7,4,4,4,3,1,1,1,1,1],67863639993309729348384312589321440),([13,8,8,7,6,3,3,3,1,1,1,1,1],65769875045577782103246258156120000),([13,8,8,7,6,4,4,1,1,1,1,1,1],44226004454566450269912602956512000),([13,8,8,7,6,4,4,3,1,1,1],139824062996512867962464071847250000)])
  · intro w hw
    have he : sparseLower [13,8,8,7,6,4,4,3,1,1,1,1,1] ([13,8,8,7,6,4,4,3,1,1,1,1,1].sum - 2) = {[11,8,8,7,6,4,4,3,1,1,1,1,1],[13,7,7,7,6,4,4,3,1,1,1,1,1],[13,8,8,7,4,4,4,3,1,1,1,1,1],[13,8,8,7,6,3,3,3,1,1,1,1,1],[13,8,8,7,6,4,4,1,1,1,1,1,1],[13,8,8,7,6,4,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_74.trans (by decide)
    · exact src64node_154.trans (by decide)
    · exact src64node_179.trans (by decide)
    · exact src64node_196.trans (by decide)
    · exact src64node_200.trans (by decide)
    · exact src64node_201.trans (by decide)
  · decide
end KiwiLean.S0047
