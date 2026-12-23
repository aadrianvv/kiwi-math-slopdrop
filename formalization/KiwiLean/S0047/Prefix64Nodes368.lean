import KiwiLean.S0047.HookData
import KiwiLean.S0047.NodeRows
import KiwiLean.S0047.Prefix64Nodes000
import KiwiLean.S0047.Prefix64Nodes016
import KiwiLean.S0047.Prefix64Nodes032
import KiwiLean.S0047.Prefix64Nodes048
import KiwiLean.S0047.Prefix64Nodes064
import KiwiLean.S0047.Prefix64Nodes080
namespace KiwiLean.S0047
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
attribute [local irreducible] mnWithIdentity
theorem src64node_368 : mnWithIdentity hookRowDimension [10,10,6,6,6,6,4,3,2,2,1,1,1] [2] = (-61560006200495425284127432686720000) := by
  apply mnWithIdentity_node (V := [([9,9,6,6,6,6,4,3,2,2,1,1,1],35268753552367170735698008310100000),([10,8,6,6,6,6,4,3,2,2,1,1,1],69400806990242737346632084639449600),([10,10,6,6,5,5,4,3,2,2,1,1,1],134662513563583742809028759002200000),([10,10,6,6,6,4,4,3,2,2,1,1,1],95271438167433396273054360110400000),([10,10,6,6,6,6,4,3,1,1,1,1,1],18500980434898892991640440930669600),([10,10,6,6,6,6,4,3,2,2,1],37800003807321752367446669193600000)])
  · intro w hw
    have he : sparseLower [10,10,6,6,6,6,4,3,2,2,1,1,1] ([10,10,6,6,6,6,4,3,2,2,1,1,1].sum - 2) = {[9,9,6,6,6,6,4,3,2,2,1,1,1],[10,8,6,6,6,6,4,3,2,2,1,1,1],[10,10,6,6,5,5,4,3,2,2,1,1,1],[10,10,6,6,6,4,4,3,2,2,1,1,1],[10,10,6,6,6,6,4,3,1,1,1,1,1],[10,10,6,6,6,6,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_7.trans (by decide)
    · exact src64node_17.trans (by decide)
    · exact src64node_26.trans (by decide)
    · exact src64node_27.trans (by decide)
    · exact src64node_28.trans (by decide)
    · exact src64node_29.trans (by decide)
  · decide
theorem src64node_369 : mnWithIdentity hookRowDimension [10,10,8,7,5,4,4,3,2,2,1,1,1] [2] = (-319897991404690891026739304400000000) := by
  apply mnWithIdentity_node (V := [([9,9,8,7,5,4,4,3,2,2,1,1,1],190848233508480361123906971375000000),([10,8,8,7,5,4,4,3,2,2,1,1,1],275400027739058481534254304124800000),([10,10,8,5,5,4,4,3,2,2,1,1,1],178677569017310984951662389657600000),([10,10,8,7,5,3,3,3,2,2,1,1,1],169371445630992704485429973529600000),([10,10,8,7,5,4,4,3,1,1,1,1,1],140158942688627977209397279777800000),([10,10,8,7,5,4,4,3,2,2,1],273596966332959314693921773500000000)])
  · intro w hw
    have he : sparseLower [10,10,8,7,5,4,4,3,2,2,1,1,1] ([10,10,8,7,5,4,4,3,2,2,1,1,1].sum - 2) = {[9,9,8,7,5,4,4,3,2,2,1,1,1],[10,8,8,7,5,4,4,3,2,2,1,1,1],[10,10,8,5,5,4,4,3,2,2,1,1,1],[10,10,8,7,5,3,3,3,2,2,1,1,1],[10,10,8,7,5,4,4,3,1,1,1,1,1],[10,10,8,7,5,4,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_8.trans (by decide)
    · exact src64node_18.trans (by decide)
    · exact src64node_31.trans (by decide)
    · exact src64node_34.trans (by decide)
    · exact src64node_35.trans (by decide)
    · exact src64node_36.trans (by decide)
  · decide
theorem src64node_370 : mnWithIdentity hookRowDimension [10,10,8,7,5,5,4,3,2,2,1,1,1] [2] = (-2254408390335603442944802807008000000) := by
  apply mnWithIdentity_node (V := [([9,9,8,7,5,5,4,3,2,2,1,1,1],1276392985704716655196689824556000000),([10,8,8,7,5,5,4,3,2,2,1,1,1],1831410184464738902202791122429920000),([10,10,8,5,5,5,4,3,2,2,1,1,1],1018462143398672614224475621048320000),([10,10,8,7,4,4,4,3,2,2,1,1,1],1077474598322163410230971929820000000),([10,10,8,7,5,5,4,3,1,1,1,1,1],913035398085919394392645136838240000),([10,10,8,7,5,5,4,3,2,2,1],1837377736086215499551762659272000000)])
  · intro w hw
    have he : sparseLower [10,10,8,7,5,5,4,3,2,2,1,1,1] ([10,10,8,7,5,5,4,3,2,2,1,1,1].sum - 2) = {[9,9,8,7,5,5,4,3,2,2,1,1,1],[10,8,8,7,5,5,4,3,2,2,1,1,1],[10,10,8,5,5,5,4,3,2,2,1,1,1],[10,10,8,7,4,4,4,3,2,2,1,1,1],[10,10,8,7,5,5,4,3,1,1,1,1,1],[10,10,8,7,5,5,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_9.trans (by decide)
    · exact src64node_19.trans (by decide)
    · exact src64node_32.trans (by decide)
    · exact src64node_33.trans (by decide)
    · exact src64node_39.trans (by decide)
    · exact src64node_41.trans (by decide)
  · decide
theorem src64node_371 : mnWithIdentity hookRowDimension [10,10,8,7,6,4,4,3,2,2,1,1,1] [2] = (-2101588549870276823002886202163200000) := by
  apply mnWithIdentity_node (V := [([9,9,8,7,6,4,4,3,2,2,1,1,1],1246792035201360517552981804506000000),([10,8,8,7,6,4,4,3,2,2,1,1,1],1776948423877157745344282465144832000),([10,10,8,7,4,4,4,3,2,2,1,1,1],1077474598322163410230971929820000000),([10,10,8,7,6,3,3,3,2,2,1,1,1],956222790190975954466313221984256000),([10,10,8,7,6,4,4,3,1,1,1,1,1],923180235842429609885896749469776000),([10,10,8,7,6,4,4,3,2,2,1],1829816510834831896672948821168000000)])
  · intro w hw
    have he : sparseLower [10,10,8,7,6,4,4,3,2,2,1,1,1] ([10,10,8,7,6,4,4,3,2,2,1,1,1].sum - 2) = {[9,9,8,7,6,4,4,3,2,2,1,1,1],[10,8,8,7,6,4,4,3,2,2,1,1,1],[10,10,8,7,4,4,4,3,2,2,1,1,1],[10,10,8,7,6,3,3,3,2,2,1,1,1],[10,10,8,7,6,4,4,3,1,1,1,1,1],[10,10,8,7,6,4,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_10.trans (by decide)
    · exact src64node_20.trans (by decide)
    · exact src64node_33.trans (by decide)
    · exact src64node_43.trans (by decide)
    · exact src64node_45.trans (by decide)
    · exact src64node_47.trans (by decide)
  · decide
theorem src64node_372 : mnWithIdentity hookRowDimension [10,10,8,7,6,6,2,2,2,2,1,1,1] [2] = (-24428573889085486223860092336000000) := by
  apply mnWithIdentity_node (V := [([9,9,8,7,6,6,2,2,2,2,1,1,1],21833037913370153312574957525300000),([10,8,8,7,6,6,2,2,2,2,1,1,1],30912248011526972417110176993600000),([10,10,8,7,5,5,2,2,2,2,1,1,1],81792100075063011910245844875000000),([10,10,8,7,6,4,2,2,2,2,1,1,1],113418378770754043182207571560000000),([10,10,8,7,6,6,2,2,1,1,1,1,1],30034059147563137973442274238100000),([10,10,8,7,6,6,2,2,2,2,1],35100003535370198626914764251200000)])
  · intro w hw
    have he : sparseLower [10,10,8,7,6,6,2,2,2,2,1,1,1] ([10,10,8,7,6,6,2,2,2,2,1,1,1].sum - 2) = {[9,9,8,7,6,6,2,2,2,2,1,1,1],[10,8,8,7,6,6,2,2,2,2,1,1,1],[10,10,8,7,5,5,2,2,2,2,1,1,1],[10,10,8,7,6,4,2,2,2,2,1,1,1],[10,10,8,7,6,6,2,2,1,1,1,1,1],[10,10,8,7,6,6,2,2,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_11.trans (by decide)
    · exact src64node_21.trans (by decide)
    · exact src64node_38.trans (by decide)
    · exact src64node_44.trans (by decide)
    · exact src64node_49.trans (by decide)
    · exact src64node_50.trans (by decide)
  · decide
theorem src64node_373 : mnWithIdentity hookRowDimension [10,10,8,7,6,6,4,3,1,1,1,1,1] [2] = (-313040707915172363791764046915968000) := by
  apply mnWithIdentity_node (V := [([9,9,8,7,6,6,4,3,1,1,1,1,1],318837758061749629787907825562560000),([10,8,8,7,6,6,4,3,1,1,1,1,1],449124699868174924772090623991280000),([10,10,8,7,5,5,4,3,1,1,1,1,1],913035398085919394392645136838240000),([10,10,8,7,6,4,4,3,1,1,1,1,1],923180235842429609885896749469776000),([10,10,8,7,6,6,4,1,1,1,1,1,1],171235942791205395578400846176256000),([10,10,8,7,6,6,4,3,1,1,1],624708430269313269847599304152480000)])
  · intro w hw
    have he : sparseLower [10,10,8,7,6,6,4,3,1,1,1,1,1] ([10,10,8,7,6,6,4,3,1,1,1,1,1].sum - 2) = {[9,9,8,7,6,6,4,3,1,1,1,1,1],[10,8,8,7,6,6,4,3,1,1,1,1,1],[10,10,8,7,5,5,4,3,1,1,1,1,1],[10,10,8,7,6,4,4,3,1,1,1,1,1],[10,10,8,7,6,6,4,1,1,1,1,1,1],[10,10,8,7,6,6,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_12.trans (by decide)
    · exact src64node_22.trans (by decide)
    · exact src64node_39.trans (by decide)
    · exact src64node_45.trans (by decide)
    · exact src64node_52.trans (by decide)
    · exact src64node_54.trans (by decide)
  · decide
theorem src64node_374 : mnWithIdentity hookRowDimension [10,10,8,7,6,6,4,3,2,2] [2] = 0 := by
  apply mnWithIdentity_node (V := [([9,9,8,7,6,6,4,3,2,2],49048744436124584104377910886400000),([10,8,8,7,6,6,4,3,2,2],69063582466480624920263609981337600),([10,10,8,7,5,5,4,3,2,2],137926544504590935752160441139200000),([10,10,8,7,6,4,4,3,2,2],137926544504590935752160441139200000),([10,10,8,7,6,6,4,3,1,1],69063582466480624920263609981337600),([10,10,8,7,6,6,4,3,2],49048744436124584104377910886400000)])
  · intro w hw
    have he : sparseLower [10,10,8,7,6,6,4,3,2,2] ([10,10,8,7,6,6,4,3,2,2].sum - 2) = {[9,9,8,7,6,6,4,3,2,2],[10,8,8,7,6,6,4,3,2,2],[10,10,8,7,5,5,4,3,2,2],[10,10,8,7,6,4,4,3,2,2],[10,10,8,7,6,6,4,3,1,1],[10,10,8,7,6,6,4,3,2]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_13.trans (by decide)
    · exact src64node_23.trans (by decide)
    · exact src64node_40.trans (by decide)
    · exact src64node_46.trans (by decide)
    · exact src64node_53.trans (by decide)
    · exact src64node_56.trans (by decide)
  · decide
theorem src64node_375 : mnWithIdentity hookRowDimension [10,10,8,7,6,6,4,3,2,2,1] [2] = (-362938812066412938183064228992000000) := by
  apply mnWithIdentity_node (V := [([9,9,8,7,6,6,4,3,2,2,1],661607209496065251896210834100000000),([10,8,8,7,6,6,4,3,2,2,1],930938052950349186439559747364480000),([10,10,8,7,5,5,4,3,2,2,1],1837377736086215499551762659272000000),([10,10,8,7,6,4,4,3,2,2,1],1829816510834831896672948821168000000),([10,10,8,7,6,6,4,3,1,1,1],624708430269313269847599304152480000)])
  · intro w hw
    have he : sparseLower [10,10,8,7,6,6,4,3,2,2,1] ([10,10,8,7,6,6,4,3,2,2,1].sum - 2) = {[9,9,8,7,6,6,4,3,2,2,1],[10,8,8,7,6,6,4,3,2,2,1],[10,10,8,7,5,5,4,3,2,2,1],[10,10,8,7,6,4,4,3,2,2,1],[10,10,8,7,6,6,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_14.trans (by decide)
    · exact src64node_24.trans (by decide)
    · exact src64node_41.trans (by decide)
    · exact src64node_47.trans (by decide)
    · exact src64node_54.trans (by decide)
  · decide
theorem src64node_376 : mnWithIdentity hookRowDimension [10,10,8,7,6,6,4,3,2,2,1,1,1] [2] = (-76065380955977846318725617713295360000) := by
  apply mnWithIdentity_node (V := [([9,9,8,7,6,6,4,3,2,2,1,1,1],41598255210300384705553072186958400000),([10,8,8,7,6,6,4,3,2,2,1,1,1],58468437562573401967001294189669376000),([10,10,8,7,5,5,4,3,2,2,1,1,1],113449786937182867378781105964432000000),([10,10,8,7,6,4,4,3,2,2,1,1,1],112369312775876363879935571621913600000),([10,10,8,7,6,6,4,3,1,1,1,1,1],29756258402381106358206015792956736000),([10,10,8,7,6,6,4,3,2,2,1],62098830744563253723122289580531200000)])
  · intro w hw
    have he : sparseLower [10,10,8,7,6,6,4,3,2,2,1,1,1] ([10,10,8,7,6,6,4,3,2,2,1,1,1].sum - 2) = {[9,9,8,7,6,6,4,3,2,2,1,1,1],[10,8,8,7,6,6,4,3,2,2,1,1,1],[10,10,8,7,5,5,4,3,2,2,1,1,1],[10,10,8,7,6,4,4,3,2,2,1,1,1],[10,10,8,7,6,6,4,3,1,1,1,1,1],[10,10,8,7,6,6,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_15.trans (by decide)
    · exact src64node_25.trans (by decide)
    · exact src64node_42.trans (by decide)
    · exact src64node_48.trans (by decide)
    · exact src64node_55.trans (by decide)
    · exact src64node_58.trans (by decide)
  · decide
theorem src64node_377 : mnWithIdentity hookRowDimension [11,7,7,7,6,6,4,3,2,2,1,1,1] [2] = (-101690227633827540336337506798000000) := by
  apply mnWithIdentity_node (V := [([9,7,7,7,6,6,4,3,2,2,1,1,1],39742621049806303638145494758400000),([11,7,6,6,6,6,4,3,2,2,1,1,1],46327644417802280796393710580000000),([11,7,7,7,5,5,4,3,2,2,1,1,1],129466724996771174039318585043750000),([11,7,7,7,6,4,4,3,2,2,1,1,1],119198303931451280119662405927600000),([11,7,7,7,6,6,4,3,1,1,1,1,1],27754507042862430420019432752750000),([11,7,7,7,6,6,4,3,2,2,1],57082276157649238838413679107500000)])
  · intro w hw
    have he : sparseLower [11,7,7,7,6,6,4,3,2,2,1,1,1] ([11,7,7,7,6,6,4,3,2,2,1,1,1].sum - 2) = {[9,7,7,7,6,6,4,3,2,2,1,1,1],[11,7,6,6,6,6,4,3,2,2,1,1,1],[11,7,7,7,5,5,4,3,2,2,1,1,1],[11,7,7,7,6,4,4,3,2,2,1,1,1],[11,7,7,7,6,6,4,3,1,1,1,1,1],[11,7,7,7,6,6,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_1.trans (by decide)
    · exact src64node_60.trans (by decide)
    · exact src64node_61.trans (by decide)
    · exact src64node_62.trans (by decide)
    · exact src64node_63.trans (by decide)
    · exact src64node_64.trans (by decide)
  · decide
theorem src64node_378 : mnWithIdentity hookRowDimension [11,8,8,7,5,5,4,3,2,2,1,1,1] [2] = (-391534632542866929489433994558625000) := by
  apply mnWithIdentity_node (V := [([9,8,8,7,5,5,4,3,2,2,1,1,1],151682158134992644066310231228400000),([11,7,7,7,5,5,4,3,2,2,1,1,1],129466724996771174039318585043750000),([11,8,8,5,5,5,4,3,2,2,1,1,1],177020367617497136095693862532000000),([11,8,8,7,4,4,4,3,2,2,1,1,1],170851476018705569231753015807400000),([11,8,8,7,5,5,4,3,1,1,1,1,1],139824062996512867962464071847250000),([11,8,8,7,5,5,4,3,2,2,1],280094894283367098417902415620625000)])
  · intro w hw
    have he : sparseLower [11,8,8,7,5,5,4,3,2,2,1,1,1] ([11,8,8,7,5,5,4,3,2,2,1,1,1].sum - 2) = {[9,8,8,7,5,5,4,3,2,2,1,1,1],[11,7,7,7,5,5,4,3,2,2,1,1,1],[11,8,8,5,5,5,4,3,2,2,1,1,1],[11,8,8,7,4,4,4,3,2,2,1,1,1],[11,8,8,7,5,5,4,3,1,1,1,1,1],[11,8,8,7,5,5,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_2.trans (by decide)
    · exact src64node_61.trans (by decide)
    · exact src64node_67.trans (by decide)
    · exact src64node_68.trans (by decide)
    · exact src64node_70.trans (by decide)
    · exact src64node_71.trans (by decide)
  · decide
theorem src64node_379 : mnWithIdentity hookRowDimension [11,8,8,7,6,4,4,3,2,2,1,1,1] [2] = (-361899018378344794407678267249600000) := by
  apply mnWithIdentity_node (V := [([9,8,8,7,6,4,4,3,2,2,1,1,1],146335291707228524887720445712000000),([11,7,7,7,6,4,4,3,2,2,1,1,1],119198303931451280119662405927600000),([11,8,8,7,4,4,4,3,2,2,1,1,1],170851476018705569231753015807400000),([11,8,8,7,6,3,3,3,2,2,1,1,1],146444122301747630770074013549200000),([11,8,8,7,6,4,4,3,1,1,1,1,1],139064687920026493472939473582200000),([11,8,8,7,6,4,4,3,2,2,1],274378671951053484164475835710000000)])
  · intro w hw
    have he : sparseLower [11,8,8,7,6,4,4,3,2,2,1,1,1] ([11,8,8,7,6,4,4,3,2,2,1,1,1].sum - 2) = {[9,8,8,7,6,4,4,3,2,2,1,1,1],[11,7,7,7,6,4,4,3,2,2,1,1,1],[11,8,8,7,4,4,4,3,2,2,1,1,1],[11,8,8,7,6,3,3,3,2,2,1,1,1],[11,8,8,7,6,4,4,3,1,1,1,1,1],[11,8,8,7,6,4,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_3.trans (by decide)
    · exact src64node_62.trans (by decide)
    · exact src64node_68.trans (by decide)
    · exact src64node_73.trans (by decide)
    · exact src64node_74.trans (by decide)
    · exact src64node_75.trans (by decide)
  · decide
theorem src64node_380 : mnWithIdentity hookRowDimension [11,8,8,7,6,6,4,3,1,1,1,1,1] [2] = (-57534285131748271272654511408125000) := by
  apply mnWithIdentity_node (V := [([9,8,8,7,6,6,4,3,1,1,1,1,1],36432292299299646063022708599600000),([11,7,7,7,6,6,4,3,1,1,1,1,1],27754507042862430420019432752750000),([11,8,8,7,5,5,4,3,1,1,1,1,1],139824062996512867962464071847250000),([11,8,8,7,6,4,4,3,1,1,1,1,1],139064687920026493472939473582200000),([11,8,8,7,6,6,4,1,1,1,1,1,1],25016927985613231630052603713200000),([11,8,8,7,6,6,4,3,1,1,1],90469623297312344056185792703125000)])
  · intro w hw
    have he : sparseLower [11,8,8,7,6,6,4,3,1,1,1,1,1] ([11,8,8,7,6,6,4,3,1,1,1,1,1].sum - 2) = {[9,8,8,7,6,6,4,3,1,1,1,1,1],[11,7,7,7,6,6,4,3,1,1,1,1,1],[11,8,8,7,5,5,4,3,1,1,1,1,1],[11,8,8,7,6,4,4,3,1,1,1,1,1],[11,8,8,7,6,6,4,1,1,1,1,1,1],[11,8,8,7,6,6,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_4.trans (by decide)
    · exact src64node_63.trans (by decide)
    · exact src64node_70.trans (by decide)
    · exact src64node_74.trans (by decide)
    · exact src64node_78.trans (by decide)
    · exact src64node_79.trans (by decide)
  · decide
theorem src64node_381 : mnWithIdentity hookRowDimension [11,8,8,7,6,6,4,3,2,2,1] [2] = (-77948486349731103455816998781250000) := by
  apply mnWithIdentity_node (V := [([9,8,8,7,6,6,4,3,2,2,1],75319635437544093692209052940000000),([11,7,7,7,6,6,4,3,2,2,1],57082276157649238838413679107500000),([11,8,8,7,5,5,4,3,2,2,1],280094894283367098417902415620625000),([11,8,8,7,6,4,4,3,2,2,1],274378671951053484164475835710000000),([11,8,8,7,6,6,4,3,1,1,1],90469623297312344056185792703125000)])
  · intro w hw
    have he : sparseLower [11,8,8,7,6,6,4,3,2,2,1] ([11,8,8,7,6,6,4,3,2,2,1].sum - 2) = {[9,8,8,7,6,6,4,3,2,2,1],[11,7,7,7,6,6,4,3,2,2,1],[11,8,8,7,5,5,4,3,2,2,1],[11,8,8,7,6,4,4,3,2,2,1],[11,8,8,7,6,6,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_5.trans (by decide)
    · exact src64node_64.trans (by decide)
    · exact src64node_71.trans (by decide)
    · exact src64node_75.trans (by decide)
    · exact src64node_79.trans (by decide)
  · decide
theorem src64node_382 : mnWithIdentity hookRowDimension [11,8,8,7,6,6,4,3,2,2,1,1,1] [2] = (-12033936549269983881726097706802000000) := by
  apply mnWithIdentity_node (V := [([9,8,8,7,6,6,4,3,2,2,1,1,1],4548401041218010714587044212617600000),([11,7,7,7,6,6,4,3,2,2,1,1,1],3430488699565651513795222423206000000),([11,8,8,7,5,5,4,3,2,2,1,1,1],16595044810086129088359856230907875000),([11,8,8,7,6,4,4,3,2,2,1,1,1],16168083172416322842051139885502400000),([11,8,8,7,6,6,4,3,1,1,1,1,1],4134964057512169235378169885114375000),([11,8,8,7,6,6,4,3,2,2,1],8589923195740367600831033265693750000)])
  · intro w hw
    have he : sparseLower [11,8,8,7,6,6,4,3,2,2,1,1,1] ([11,8,8,7,6,6,4,3,2,2,1,1,1].sum - 2) = {[9,8,8,7,6,6,4,3,2,2,1,1,1],[11,7,7,7,6,6,4,3,2,2,1,1,1],[11,8,8,7,5,5,4,3,2,2,1,1,1],[11,8,8,7,6,4,4,3,2,2,1,1,1],[11,8,8,7,6,6,4,3,1,1,1,1,1],[11,8,8,7,6,6,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_6.trans (by decide)
    · exact src64node_65.trans (by decide)
    · exact src64node_72.trans (by decide)
    · exact src64node_76.trans (by decide)
    · exact src64node_80.trans (by decide)
    · exact src64node_82.trans (by decide)
  · decide
theorem src64node_383 : mnWithIdentity hookRowDimension [11,10,6,6,6,6,4,3,2,2,1,1,1] [2] = (-598035386322747677692270575693000000) := by
  apply mnWithIdentity_node (V := [([11,8,6,6,6,6,4,3,2,2,1,1,1],577891036467665650654215145774920000),([11,10,6,6,5,5,4,3,2,2,1,1,1],1644597312387556113653744083155750000),([11,10,6,6,6,4,4,3,2,2,1,1,1],1168332582185256594823675169211000000),([11,10,6,6,6,6,4,3,1,1,1,1,1],229572359525120077905951214873170000),([11,10,6,6,6,6,4,3,2,2,1],470089333062993731610465592650000000)])
  · intro w hw
    have he : sparseLower [11,10,6,6,6,6,4,3,2,2,1,1,1] ([11,10,6,6,6,6,4,3,2,2,1,1,1].sum - 2) = {[11,8,6,6,6,6,4,3,2,2,1,1,1],[11,10,6,6,5,5,4,3,2,2,1,1,1],[11,10,6,6,6,4,4,3,2,2,1,1,1],[11,10,6,6,6,6,4,3,1,1,1,1,1],[11,10,6,6,6,6,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_66.trans (by decide)
    · exact src64node_86.trans (by decide)
    · exact src64node_87.trans (by decide)
    · exact src64node_89.trans (by decide)
    · exact src64node_91.trans (by decide)
  · decide
end KiwiLean.S0047
