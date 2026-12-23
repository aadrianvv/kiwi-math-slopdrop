import KiwiLean.S0047.HookData
import KiwiLean.S0047.NodeRows
import KiwiLean.S0047.Prefix64Nodes064
import KiwiLean.S0047.Prefix64Nodes080
import KiwiLean.S0047.Prefix64Nodes144
import KiwiLean.S0047.Prefix64Nodes160
import KiwiLean.S0047.Prefix64Nodes176
import KiwiLean.S0047.Prefix64Nodes192
import KiwiLean.S0047.Prefix64Nodes208
import KiwiLean.S0047.Prefix64Nodes224
import KiwiLean.S0047.Prefix64Nodes240
namespace KiwiLean.S0047
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
attribute [local irreducible] mnWithIdentity
theorem src64node_416 : mnWithIdentity hookRowDimension [13,8,8,7,6,4,4,3,2,2,1] [2] = 67126420913777800557295676863500000 := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,4,4,3,2,2,1],274378671951053484164475835710000000),([13,7,7,7,6,4,4,3,2,2,1],81928657320405725808391646633400000),([13,8,8,7,4,4,4,3,2,2,1],129574333703261996833325291400150000),([13,8,8,7,6,3,3,3,2,2,1],115073864423619086669649731766000000),([13,8,8,7,6,4,4,3,1,1,1],139824062996512867962464071847250000)])
  · intro w hw
    have he : sparseLower [13,8,8,7,6,4,4,3,2,2,1] ([13,8,8,7,6,4,4,3,2,2,1].sum - 2) = {[11,8,8,7,6,4,4,3,2,2,1],[13,7,7,7,6,4,4,3,2,2,1],[13,8,8,7,4,4,4,3,2,2,1],[13,8,8,7,6,3,3,3,2,2,1],[13,8,8,7,6,4,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_75.trans (by decide)
    · exact src64node_155.trans (by decide)
    · exact src64node_180.trans (by decide)
    · exact src64node_197.trans (by decide)
    · exact src64node_201.trans (by decide)
  · decide
theorem src64node_417 : mnWithIdentity hookRowDimension [13,8,8,7,6,4,4,3,2,2,1,1,1] [2] = (-6199884110183895695865285538544390400) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,4,4,3,2,2,1,1,1],16168083172416322842051139885502400000),([13,7,7,7,6,4,4,3,2,2,1,1,1],4797195397472607076891239036611270400),([13,8,8,7,4,4,4,3,2,2,1,1,1],7479784428384737799746566075857531600),([13,8,8,7,6,3,3,3,2,2,1,1,1],6495116686859319300430299135617932800),([13,8,8,7,6,4,4,3,1,1,1,1,1],6226553652155840591318147343745618800),([13,8,8,7,6,4,4,3,2,2,1],12328885974497189369023305983929500000)])
  · intro w hw
    have he : sparseLower [13,8,8,7,6,4,4,3,2,2,1,1,1] ([13,8,8,7,6,4,4,3,2,2,1,1,1].sum - 2) = {[11,8,8,7,6,4,4,3,2,2,1,1,1],[13,7,7,7,6,4,4,3,2,2,1,1,1],[13,8,8,7,4,4,4,3,2,2,1,1,1],[13,8,8,7,6,3,3,3,2,2,1,1,1],[13,8,8,7,6,4,4,3,1,1,1,1,1],[13,8,8,7,6,4,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_76.trans (by decide)
    · exact src64node_156.trans (by decide)
    · exact src64node_181.trans (by decide)
    · exact src64node_198.trans (by decide)
    · exact src64node_202.trans (by decide)
    · exact src64node_204.trans (by decide)
  · decide
theorem src64node_418 : mnWithIdentity hookRowDimension [13,8,8,7,6,6,2,2,2,2,1,1,1] [2] = (-22843047271660878081515238291949200) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,6,2,2,2,2,1,1,1],277202224016410350479520608910000000),([13,7,7,7,6,6,2,2,2,2,1,1,1],78555275685349625981681362451952000),([13,8,8,7,5,5,2,2,2,2,1,1,1],551175042123029520375954802726198500),([13,8,8,7,6,4,2,2,2,2,1,1,1],755897200625869056515595158024500800),([13,8,8,7,6,6,2,2,1,1,1,1,1],196639794580441060813043625175129500),([13,8,8,7,6,6,2,2,2,2,1],229572359525120077905951214873170000)])
  · intro w hw
    have he : sparseLower [13,8,8,7,6,6,2,2,2,2,1,1,1] ([13,8,8,7,6,6,2,2,2,2,1,1,1].sum - 2) = {[11,8,8,7,6,6,2,2,2,2,1,1,1],[13,7,7,7,6,6,2,2,2,2,1,1,1],[13,8,8,7,5,5,2,2,2,2,1,1,1],[13,8,8,7,6,4,2,2,2,2,1,1,1],[13,8,8,7,6,6,2,2,1,1,1,1,1],[13,8,8,7,6,6,2,2,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_77.trans (by decide)
    · exact src64node_157.trans (by decide)
    · exact src64node_188.trans (by decide)
    · exact src64node_199.trans (by decide)
    · exact src64node_207.trans (by decide)
    · exact src64node_209.trans (by decide)
  · decide
theorem src64node_419 : mnWithIdentity hookRowDimension [13,8,8,7,6,6,4,1,1,1,1,1,1] [2] = 7560772190113479488843771525846400 := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,6,4,1,1,1,1,1,1],25016927985613231630052603713200000),([13,7,7,7,6,6,4,1,1,1,1,1,1],7010598353185831961768865275381760),([13,8,8,7,5,5,4,1,1,1,1,1,1],41793574209565295505067409793903840),([13,8,8,7,6,4,4,1,1,1,1,1,1],44226004454566450269912602956512000),([13,8,8,7,6,6,2,1,1,1,1,1,1],14876519355547355475734272678170000),([13,8,8,7,6,6,4,1,1,1,1],27754507042862430420019432752750000)])
  · intro w hw
    have he : sparseLower [13,8,8,7,6,6,4,1,1,1,1,1,1] ([13,8,8,7,6,6,4,1,1,1,1,1,1].sum - 2) = {[11,8,8,7,6,6,4,1,1,1,1,1,1],[13,7,7,7,6,6,4,1,1,1,1,1,1],[13,8,8,7,5,5,4,1,1,1,1,1,1],[13,8,8,7,6,4,4,1,1,1,1,1,1],[13,8,8,7,6,6,2,1,1,1,1,1,1],[13,8,8,7,6,6,4,1,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_78.trans (by decide)
    · exact src64node_158.trans (by decide)
    · exact src64node_189.trans (by decide)
    · exact src64node_200.trans (by decide)
    · exact src64node_206.trans (by decide)
    · exact src64node_211.trans (by decide)
  · decide
theorem src64node_420 : mnWithIdentity hookRowDimension [13,8,8,7,6,6,4,3,1,1,1] [2] = 57534285131748271272654511408125000 := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,6,4,3,1,1,1],90469623297312344056185792703125000),([13,7,7,7,6,6,4,3,1,1,1],25016927985613231630052603713200000),([13,8,8,7,5,5,4,3,1,1,1],139064687920026493472939473582200000),([13,8,8,7,6,4,4,3,1,1,1],139824062996512867962464071847250000),([13,8,8,7,6,6,4,1,1,1,1],27754507042862430420019432752750000),([13,8,8,7,6,6,4,3,1],36432292299299646063022708599600000)])
  · intro w hw
    have he : sparseLower [13,8,8,7,6,6,4,3,1,1,1] ([13,8,8,7,6,6,4,3,1,1,1].sum - 2) = {[11,8,8,7,6,6,4,3,1,1,1],[13,7,7,7,6,6,4,3,1,1,1],[13,8,8,7,5,5,4,3,1,1,1],[13,8,8,7,6,4,4,3,1,1,1],[13,8,8,7,6,6,4,1,1,1,1],[13,8,8,7,6,6,4,3,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_79.trans (by decide)
    · exact src64node_159.trans (by decide)
    · exact src64node_190.trans (by decide)
    · exact src64node_201.trans (by decide)
    · exact src64node_211.trans (by decide)
    · exact src64node_213.trans (by decide)
  · decide
theorem src64node_421 : mnWithIdentity hookRowDimension [13,8,8,7,6,6,4,3,1,1,1,1,1] [2] = 0 := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,6,4,3,1,1,1,1,1],4134964057512169235378169885114375000),([13,7,7,7,6,6,4,3,1,1,1,1,1],1136177857296143781368977666565827200),([13,8,8,7,5,5,4,3,1,1,1,1,1],6226553652155840591318147343745618800),([13,8,8,7,6,4,4,3,1,1,1,1,1],6226553652155840591318147343745618800),([13,8,8,7,6,6,4,1,1,1,1,1,1],1136177857296143781368977666565827200),([13,8,8,7,6,6,4,3,1,1,1],4134964057512169235378169885114375000)])
  · intro w hw
    have he : sparseLower [13,8,8,7,6,6,4,3,1,1,1,1,1] ([13,8,8,7,6,6,4,3,1,1,1,1,1].sum - 2) = {[11,8,8,7,6,6,4,3,1,1,1,1,1],[13,7,7,7,6,6,4,3,1,1,1,1,1],[13,8,8,7,5,5,4,3,1,1,1,1,1],[13,8,8,7,6,4,4,3,1,1,1,1,1],[13,8,8,7,6,6,4,1,1,1,1,1,1],[13,8,8,7,6,6,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_80.trans (by decide)
    · exact src64node_160.trans (by decide)
    · exact src64node_191.trans (by decide)
    · exact src64node_202.trans (by decide)
    · exact src64node_212.trans (by decide)
    · exact src64node_215.trans (by decide)
  · decide
theorem src64node_422 : mnWithIdentity hookRowDimension [13,8,8,7,6,6,4,3,2,2] [2] = 313040707915172363791764046915968000 := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,6,4,3,2,2],624708430269313269847599304152480000),([13,7,7,7,6,6,4,3,2,2],171235942791205395578400846176256000),([13,8,8,7,5,5,4,3,2,2],923180235842429609885896749469776000),([13,8,8,7,6,4,4,3,2,2],913035398085919394392645136838240000),([13,8,8,7,6,6,4,3,1,1],449124699868174924772090623991280000),([13,8,8,7,6,6,4,3,2],318837758061749629787907825562560000)])
  · intro w hw
    have he : sparseLower [13,8,8,7,6,6,4,3,2,2] ([13,8,8,7,6,6,4,3,2,2].sum - 2) = {[11,8,8,7,6,6,4,3,2,2],[13,7,7,7,6,6,4,3,2,2],[13,8,8,7,5,5,4,3,2,2],[13,8,8,7,6,4,4,3,2,2],[13,8,8,7,6,6,4,3,1,1],[13,8,8,7,6,6,4,3,2]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_81.trans (by decide)
    · exact src64node_161.trans (by decide)
    · exact src64node_192.trans (by decide)
    · exact src64node_203.trans (by decide)
    · exact src64node_214.trans (by decide)
    · exact src64node_217.trans (by decide)
  · decide
theorem src64node_423 : mnWithIdentity hookRowDimension [13,8,8,7,6,6,4,3,2,2,1] [2] = 1921384827194367174393242491002000000 := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,6,4,3,2,2,1],8589923195740367600831033265693750000),([13,7,7,7,6,6,4,3,2,2,1],2345074814729535320541495963376800000),([13,8,8,7,5,5,4,3,2,2,1],12517385470801485239541430910130075000),([13,8,8,7,6,4,4,3,2,2,1],12328885974497189369023305983929500000),([13,8,8,7,6,6,4,3,1,1,1],4134964057512169235378169885114375000)])
  · intro w hw
    have he : sparseLower [13,8,8,7,6,6,4,3,2,2,1] ([13,8,8,7,6,6,4,3,2,2,1].sum - 2) = {[11,8,8,7,6,6,4,3,2,2,1],[13,7,7,7,6,6,4,3,2,2,1],[13,8,8,7,5,5,4,3,2,2,1],[13,8,8,7,6,4,4,3,2,2,1],[13,8,8,7,6,6,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_82.trans (by decide)
    · exact src64node_162.trans (by decide)
    · exact src64node_193.trans (by decide)
    · exact src64node_204.trans (by decide)
    · exact src64node_215.trans (by decide)
  · decide
theorem src64node_424 : mnWithIdentity hookRowDimension [13,8,8,7,6,6,4,3,2,2,1,1,1] [2] = (-236875478071586438772561046772879280000) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,6,4,3,2,2,1,1,1],560528097163365038701452445816830000000),([13,7,7,7,6,6,4,3,2,2,1,1,1],152057622122574944708298614640327936000),([13,8,8,7,5,5,4,3,2,2,1,1,1],800172542970609038247613414818385386000),([13,8,8,7,6,4,4,3,2,2,1,1,1],783842491073249670120111100230255072000),([13,8,8,7,6,6,4,3,1,1,1,1,1],203909508198263427303707662227058530000),([13,8,8,7,6,6,4,3,2,2,1],425106393016753737334504901134192500000)])
  · intro w hw
    have he : sparseLower [13,8,8,7,6,6,4,3,2,2,1,1,1] ([13,8,8,7,6,6,4,3,2,2,1,1,1].sum - 2) = {[11,8,8,7,6,6,4,3,2,2,1,1,1],[13,7,7,7,6,6,4,3,2,2,1,1,1],[13,8,8,7,5,5,4,3,2,2,1,1,1],[13,8,8,7,6,4,4,3,2,2,1,1,1],[13,8,8,7,6,6,4,3,1,1,1,1,1],[13,8,8,7,6,6,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_83.trans (by decide)
    · exact src64node_163.trans (by decide)
    · exact src64node_194.trans (by decide)
    · exact src64node_205.trans (by decide)
    · exact src64node_216.trans (by decide)
    · exact src64node_219.trans (by decide)
  · decide
theorem src64node_425 : mnWithIdentity hookRowDimension [13,10,6,5,5,5,4,3,2,2,1,1,1] [2] = (-77636500531135010473123685698128000) := by
  apply mnWithIdentity_node (V := [([11,10,6,5,5,5,4,3,2,2,1,1,1],163223191906133388723529487952300000),([13,8,6,5,5,5,4,3,2,2,1,1,1],153168643284715571978160071494438320),([13,10,6,5,4,4,4,3,2,2,1,1,1],172035427313310534571126348990170000),([13,10,6,5,5,5,4,3,1,1,1,1,1],75021376302717831172976361548296320),([13,10,6,5,5,5,4,3,2,2,1],146971532105955605430710534606400000)])
  · intro w hw
    have he : sparseLower [13,10,6,5,5,5,4,3,2,2,1,1,1] ([13,10,6,5,5,5,4,3,2,2,1,1,1].sum - 2) = {[11,10,6,5,5,5,4,3,2,2,1,1,1],[13,8,6,5,5,5,4,3,2,2,1,1,1],[13,10,6,5,4,4,4,3,2,2,1,1,1],[13,10,6,5,5,5,4,3,1,1,1,1,1],[13,10,6,5,5,5,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_84.trans (by decide)
    · exact src64node_164.trans (by decide)
    · exact src64node_223.trans (by decide)
    · exact src64node_225.trans (by decide)
    · exact src64node_226.trans (by decide)
  · decide
theorem src64node_426 : mnWithIdentity hookRowDimension [13,10,6,6,5,4,4,3,2,2,1,1,1] [2] = (-104693888096080655245114681440000000) := by
  apply mnWithIdentity_node (V := [([11,10,6,6,5,4,4,3,2,2,1,1,1],272515555398836945861139474000000000),([13,8,6,6,5,4,4,3,2,2,1,1,1],247860024965152633380828873712320000),([13,10,5,5,5,4,4,3,2,2,1,1,1],73704497219640781292560735733760000),([13,10,6,6,5,3,3,3,2,2,1,1,1],171977160179161823015975050045440000),([13,10,6,6,5,4,4,3,1,1,1,1,1],129831441648413284151862743373120000),([13,10,6,6,5,4,4,3,2,2,1],249556369412854346026684500000000000)])
  · intro w hw
    have he : sparseLower [13,10,6,6,5,4,4,3,2,2,1,1,1] ([13,10,6,6,5,4,4,3,2,2,1,1,1].sum - 2) = {[11,10,6,6,5,4,4,3,2,2,1,1,1],[13,8,6,6,5,4,4,3,2,2,1,1,1],[13,10,5,5,5,4,4,3,2,2,1,1,1],[13,10,6,6,5,3,3,3,2,2,1,1,1],[13,10,6,6,5,4,4,3,1,1,1,1,1],[13,10,6,6,5,4,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_85.trans (by decide)
    · exact src64node_165.trans (by decide)
    · exact src64node_221.trans (by decide)
    · exact src64node_229.trans (by decide)
    · exact src64node_230.trans (by decide)
    · exact src64node_231.trans (by decide)
  · decide
theorem src64node_427 : mnWithIdentity hookRowDimension [13,10,6,6,5,5,4,3,2,2,1,1,1] [2] = (-693354904020312154483630436839170000) := by
  apply mnWithIdentity_node (V := [([11,10,6,6,5,5,4,3,2,2,1,1,1],1644597312387556113653744083155750000),([13,8,6,6,5,5,4,3,2,2,1,1,1],1473140567128824354459370109104566900),([13,10,5,5,5,5,4,3,2,2,1,1,1],375478348023307505197289098103673600),([13,10,6,6,4,4,4,3,2,2,1,1,1],1181854950034622990597097335521312500),([13,10,6,6,5,5,4,3,1,1,1,1,1],755897200625869056515595158024500800),([13,10,6,6,5,5,4,3,2,2,1],1497862284852893070286763037450000000)])
  · intro w hw
    have he : sparseLower [13,10,6,6,5,5,4,3,2,2,1,1,1] ([13,10,6,6,5,5,4,3,2,2,1,1,1].sum - 2) = {[11,10,6,6,5,5,4,3,2,2,1,1,1],[13,8,6,6,5,5,4,3,2,2,1,1,1],[13,10,5,5,5,5,4,3,2,2,1,1,1],[13,10,6,6,4,4,4,3,2,2,1,1,1],[13,10,6,6,5,5,4,3,1,1,1,1,1],[13,10,6,6,5,5,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_86.trans (by decide)
    · exact src64node_166.trans (by decide)
    · exact src64node_222.trans (by decide)
    · exact src64node_228.trans (by decide)
    · exact src64node_234.trans (by decide)
    · exact src64node_236.trans (by decide)
  · decide
theorem src64node_428 : mnWithIdentity hookRowDimension [13,10,6,6,6,4,4,3,2,2,1,1,1] [2] = (-419060656276012840621974439847850000) := by
  apply mnWithIdentity_node (V := [([11,10,6,6,6,4,4,3,2,2,1,1,1],1168332582185256594823675169211000000),([13,8,6,6,6,4,4,3,2,2,1,1,1],1030768909944366895248538851851592000),([13,10,6,5,5,4,4,3,2,2,1,1,1],1547300884711432026911905624053600000),([13,10,6,6,4,4,4,3,2,2,1,1,1],1181854950034622990597097335521312500),([13,10,6,6,6,3,3,3,2,2,1,1,1],625797246705512508662148496839456000),([13,10,6,6,6,4,4,3,1,1,1,1,1],551175042123029520375954802726198500),([13,10,6,6,6,4,4,3,2,2,1],1075743924900285265341276872812500000)])
  · intro w hw
    have he : sparseLower [13,10,6,6,6,4,4,3,2,2,1,1,1] ([13,10,6,6,6,4,4,3,2,2,1,1,1].sum - 2) = {[11,10,6,6,6,4,4,3,2,2,1,1,1],[13,8,6,6,6,4,4,3,2,2,1,1,1],[13,10,6,5,5,4,4,3,2,2,1,1,1],[13,10,6,6,4,4,4,3,2,2,1,1,1],[13,10,6,6,6,3,3,3,2,2,1,1,1],[13,10,6,6,6,4,4,3,1,1,1,1,1],[13,10,6,6,6,4,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_87.trans (by decide)
    · exact src64node_167.trans (by decide)
    · exact src64node_224.trans (by decide)
    · exact src64node_228.trans (by decide)
    · exact src64node_238.trans (by decide)
    · exact src64node_240.trans (by decide)
    · exact src64node_242.trans (by decide)
  · decide
theorem src64node_429 : mnWithIdentity hookRowDimension [13,10,6,6,6,6,2,2,2,2,1,1,1] [2] = 0 := by
  apply mnWithIdentity_node (V := [([11,10,6,6,6,6,2,2,2,2,1,1,1],16904349528740162549417143987200000),([13,8,6,6,6,6,2,2,2,2,1,1,1],14689500255077617292610756107358720),([13,10,6,6,5,5,2,2,2,2,1,1,1],73495109443448619982070506370880000),([13,10,6,6,6,4,2,2,2,2,1,1,1],73495109443448619982070506370880000),([13,10,6,6,6,6,2,2,1,1,1,1,1],14689500255077617292610756107358720),([13,10,6,6,6,6,2,2,2,2,1],16904349528740162549417143987200000)])
  · intro w hw
    have he : sparseLower [13,10,6,6,6,6,2,2,2,2,1,1,1] ([13,10,6,6,6,6,2,2,2,2,1,1,1].sum - 2) = {[11,10,6,6,6,6,2,2,2,2,1,1,1],[13,8,6,6,6,6,2,2,2,2,1,1,1],[13,10,6,6,5,5,2,2,2,2,1,1,1],[13,10,6,6,6,4,2,2,2,2,1,1,1],[13,10,6,6,6,6,2,2,1,1,1,1,1],[13,10,6,6,6,6,2,2,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_88.trans (by decide)
    · exact src64node_168.trans (by decide)
    · exact src64node_233.trans (by decide)
    · exact src64node_239.trans (by decide)
    · exact src64node_244.trans (by decide)
    · exact src64node_245.trans (by decide)
  · decide
theorem src64node_430 : mnWithIdentity hookRowDimension [13,10,6,6,6,6,4,3,1,1,1,1,1] [2] = 22843047271660878081515238291949200 := by
  apply mnWithIdentity_node (V := [([11,10,6,6,6,6,4,3,1,1,1,1,1],229572359525120077905951214873170000),([13,8,6,6,6,6,4,3,1,1,1,1,1],196639794580441060813043625175129500),([13,10,6,6,5,5,4,3,1,1,1,1,1],755897200625869056515595158024500800),([13,10,6,6,6,4,4,3,1,1,1,1,1],551175042123029520375954802726198500),([13,10,6,6,6,6,4,1,1,1,1,1,1],78555275685349625981681362451952000),([13,10,6,6,6,6,4,3,1,1,1],277202224016410350479520608910000000)])
  · intro w hw
    have he : sparseLower [13,10,6,6,6,6,4,3,1,1,1,1,1] ([13,10,6,6,6,6,4,3,1,1,1,1,1].sum - 2) = {[11,10,6,6,6,6,4,3,1,1,1,1,1],[13,8,6,6,6,6,4,3,1,1,1,1,1],[13,10,6,6,5,5,4,3,1,1,1,1,1],[13,10,6,6,6,4,4,3,1,1,1,1,1],[13,10,6,6,6,6,4,1,1,1,1,1,1],[13,10,6,6,6,6,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_89.trans (by decide)
    · exact src64node_169.trans (by decide)
    · exact src64node_234.trans (by decide)
    · exact src64node_240.trans (by decide)
    · exact src64node_247.trans (by decide)
    · exact src64node_249.trans (by decide)
  · decide
theorem src64node_431 : mnWithIdentity hookRowDimension [13,10,6,6,6,6,4,3,2,2] [2] = 24428573889085486223860092336000000 := by
  apply mnWithIdentity_node (V := [([11,10,6,6,6,6,4,3,2,2],35100003535370198626914764251200000),([13,8,6,6,6,6,4,3,2,2],30034059147563137973442274238100000),([13,10,6,6,5,5,4,3,2,2],113418378770754043182207571560000000),([13,10,6,6,6,4,4,3,2,2],81792100075063011910245844875000000),([13,10,6,6,6,6,4,3,1,1],30912248011526972417110176993600000),([13,10,6,6,6,6,4,3,2],21833037913370153312574957525300000)])
  · intro w hw
    have he : sparseLower [13,10,6,6,6,6,4,3,2,2] ([13,10,6,6,6,6,4,3,2,2].sum - 2) = {[11,10,6,6,6,6,4,3,2,2],[13,8,6,6,6,6,4,3,2,2],[13,10,6,6,5,5,4,3,2,2],[13,10,6,6,6,4,4,3,2,2],[13,10,6,6,6,6,4,3,1,1],[13,10,6,6,6,6,4,3,2]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_90.trans (by decide)
    · exact src64node_170.trans (by decide)
    · exact src64node_235.trans (by decide)
    · exact src64node_241.trans (by decide)
    · exact src64node_248.trans (by decide)
    · exact src64node_251.trans (by decide)
  · decide
end KiwiLean.S0047
