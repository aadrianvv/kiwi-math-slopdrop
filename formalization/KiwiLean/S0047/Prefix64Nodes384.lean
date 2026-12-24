import KiwiLean.S0047.HookData
import KiwiLean.S0047.NodeRows
import KiwiLean.S0047.Prefix64Nodes064
import KiwiLean.S0047.Prefix64Nodes080
import KiwiLean.S0047.Prefix64Nodes096
import KiwiLean.S0047.Prefix64Nodes112
import KiwiLean.S0047.Prefix64Nodes128
namespace KiwiLean.S0047
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
attribute [local irreducible] mnWithIdentity
theorem src64node_384 : mnWithIdentity hookRowDimension [11,10,8,5,5,5,4,3,2,2,1,1,1] [2] = (-234185408300698492169813489208000000) := by
  apply mnWithIdentity_node (V := [([11,8,8,5,5,5,4,3,2,2,1,1,1],177020367617497136095693862532000000),([11,10,6,5,5,5,4,3,2,2,1,1,1],163223191906133388723529487952300000),([11,10,8,5,4,4,4,3,2,2,1,1,1],231909625336020857919887402008800000),([11,10,8,5,5,5,4,3,1,1,1,1,1],115073864423619086669649731766000000),([11,10,8,5,5,5,4,3,2,2,1],227445478064689072399499705917500000)])
  · intro w hw
    have he : sparseLower [11,10,8,5,5,5,4,3,2,2,1,1,1] ([11,10,8,5,5,5,4,3,2,2,1,1,1].sum - 2) = {[11,8,8,5,5,5,4,3,2,2,1,1,1],[11,10,6,5,5,5,4,3,2,2,1,1,1],[11,10,8,5,4,4,4,3,2,2,1,1,1],[11,10,8,5,5,5,4,3,1,1,1,1,1],[11,10,8,5,5,5,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_67.trans (by decide)
    · exact src64node_84.trans (by decide)
    · exact src64node_93.trans (by decide)
    · exact src64node_95.trans (by decide)
    · exact src64node_96.trans (by decide)
  · decide
theorem src64node_385 : mnWithIdentity hookRowDimension [11,10,8,7,4,4,4,3,2,2,1,1,1] [2] = (-200067781630976498869930296871875000) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,4,4,4,3,2,2,1,1,1],170851476018705569231753015807400000),([11,10,8,5,4,4,4,3,2,2,1,1,1],231909625336020857919887402008800000),([11,10,8,7,4,3,3,3,2,2,1,1,1],225050158537244520815775506116050000),([11,10,8,7,4,4,4,3,1,1,1,1,1],129574333703261996833325291400150000),([11,10,8,7,4,4,4,3,2,2,1],248204390745196408372469917171875000)])
  · intro w hw
    have he : sparseLower [11,10,8,7,4,4,4,3,2,2,1,1,1] ([11,10,8,7,4,4,4,3,2,2,1,1,1].sum - 2) = {[11,8,8,7,4,4,4,3,2,2,1,1,1],[11,10,8,5,4,4,4,3,2,2,1,1,1],[11,10,8,7,4,3,3,3,2,2,1,1,1],[11,10,8,7,4,4,4,3,1,1,1,1,1],[11,10,8,7,4,4,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_68.trans (by decide)
    · exact src64node_93.trans (by decide)
    · exact src64node_98.trans (by decide)
    · exact src64node_99.trans (by decide)
    · exact src64node_100.trans (by decide)
  · decide
theorem src64node_386 : mnWithIdentity hookRowDimension [11,10,8,7,5,4,4,3,2,2,1,1,1] [2] = (-2953603613821719874536655509375000000) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,5,4,4,3,2,2,1,1,1],2432201331934619741810669805450000000),([11,10,8,5,5,4,4,3,2,2,1,1,1],2282456815013932297579829390400000000),([11,10,8,7,5,3,3,3,2,2,1,1,1],2214945875269435843304705835900000000),([11,10,8,7,5,4,4,3,1,1,1,1,1],1844589665605877577297587814637500000),([11,10,8,7,5,4,4,3,2,2,1],3608726219894958493324861054687500000)])
  · intro w hw
    have he : sparseLower [11,10,8,7,5,4,4,3,2,2,1,1,1] ([11,10,8,7,5,4,4,3,2,2,1,1,1].sum - 2) = {[11,8,8,7,5,4,4,3,2,2,1,1,1],[11,10,8,5,5,4,4,3,2,2,1,1,1],[11,10,8,7,5,3,3,3,2,2,1,1,1],[11,10,8,7,5,4,4,3,1,1,1,1,1],[11,10,8,7,5,4,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_69.trans (by decide)
    · exact src64node_94.trans (by decide)
    · exact src64node_102.trans (by decide)
    · exact src64node_104.trans (by decide)
    · exact src64node_106.trans (by decide)
  · decide
theorem src64node_387 : mnWithIdentity hookRowDimension [11,10,8,7,5,5,4,3,1,1,1,1,1] [2] = (-67126420913777800557295676863500000) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,5,5,4,3,1,1,1,1,1],139824062996512867962464071847250000),([11,10,8,5,5,5,4,3,1,1,1,1,1],115073864423619086669649731766000000),([11,10,8,7,4,4,4,3,1,1,1,1,1],129574333703261996833325291400150000),([11,10,8,7,5,5,4,1,1,1,1,1,1],81928657320405725808391646633400000),([11,10,8,7,5,5,4,3,1,1,1],274378671951053484164475835710000000)])
  · intro w hw
    have he : sparseLower [11,10,8,7,5,5,4,3,1,1,1,1,1] ([11,10,8,7,5,5,4,3,1,1,1,1,1].sum - 2) = {[11,8,8,7,5,5,4,3,1,1,1,1,1],[11,10,8,5,5,5,4,3,1,1,1,1,1],[11,10,8,7,4,4,4,3,1,1,1,1,1],[11,10,8,7,5,5,4,1,1,1,1,1,1],[11,10,8,7,5,5,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_70.trans (by decide)
    · exact src64node_95.trans (by decide)
    · exact src64node_99.trans (by decide)
    · exact src64node_109.trans (by decide)
    · exact src64node_110.trans (by decide)
  · decide
theorem src64node_388 : mnWithIdentity hookRowDimension [11,10,8,7,5,5,4,3,2,2,1] [2] = (-15042690348193721719543631343750000) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,5,5,4,3,2,2,1],280094894283367098417902415620625000),([11,10,8,5,5,5,4,3,2,2,1],227445478064689072399499705917500000),([11,10,8,7,4,4,4,3,2,2,1],248204390745196408372469917171875000),([11,10,8,7,5,5,4,3,1,1,1],274378671951053484164475835710000000)])
  · intro w hw
    have he : sparseLower [11,10,8,7,5,5,4,3,2,2,1] ([11,10,8,7,5,5,4,3,2,2,1].sum - 2) = {[11,8,8,7,5,5,4,3,2,2,1],[11,10,8,5,5,5,4,3,2,2,1],[11,10,8,7,4,4,4,3,2,2,1],[11,10,8,7,5,5,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact src64node_71.trans (by decide)
    · exact src64node_96.trans (by decide)
    · exact src64node_100.trans (by decide)
    · exact src64node_110.trans (by decide)
  · decide
theorem src64node_389 : mnWithIdentity hookRowDimension [11,10,8,7,5,5,4,3,2,2,1,1,1] [2] = (-21629624516661735735128606989350000000) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,5,5,4,3,2,2,1,1,1],16595044810086129088359856230907875000),([11,10,8,5,5,5,4,3,2,2,1,1,1],13348568273139814053679368884856000000),([11,10,8,7,4,4,4,3,2,2,1,1,1],14378784479826267505738903509965625000),([11,10,8,7,5,5,4,3,1,1,1,1,1],12328885974497189369023305983929500000),([11,10,8,7,5,5,4,3,2,2,1],24865567145564222002405622611218750000)])
  · intro w hw
    have he : sparseLower [11,10,8,7,5,5,4,3,2,2,1,1,1] ([11,10,8,7,5,5,4,3,2,2,1,1,1].sum - 2) = {[11,8,8,7,5,5,4,3,2,2,1,1,1],[11,10,8,5,5,5,4,3,2,2,1,1,1],[11,10,8,7,4,4,4,3,2,2,1,1,1],[11,10,8,7,5,5,4,3,1,1,1,1,1],[11,10,8,7,5,5,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_72.trans (by decide)
    · exact src64node_97.trans (by decide)
    · exact src64node_101.trans (by decide)
    · exact src64node_111.trans (by decide)
    · exact src64node_113.trans (by decide)
  · decide
theorem src64node_390 : mnWithIdentity hookRowDimension [11,10,8,7,6,3,3,3,2,2,1,1,1] [2] = (-132497063034914523077686012258800000) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,3,3,3,2,2,1,1,1],146444122301747630770074013549200000),([11,10,8,7,4,3,3,3,2,2,1,1,1],225050158537244520815775506116050000),([11,10,8,7,6,3,2,2,2,2,1,1,1],146971532105955605430710534606400000),([11,10,8,7,6,3,3,3,1,1,1,1,1],129574333703261996833325291400150000),([11,10,8,7,6,3,3,3,2,2,1],227445478064689072399499705917500000)])
  · intro w hw
    have he : sparseLower [11,10,8,7,6,3,3,3,2,2,1,1,1] ([11,10,8,7,6,3,3,3,2,2,1,1,1].sum - 2) = {[11,8,8,7,6,3,3,3,2,2,1,1,1],[11,10,8,7,4,3,3,3,2,2,1,1,1],[11,10,8,7,6,3,2,2,2,2,1,1,1],[11,10,8,7,6,3,3,3,1,1,1,1,1],[11,10,8,7,6,3,3,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_73.trans (by decide)
    · exact src64node_98.trans (by decide)
    · exact src64node_115.trans (by decide)
    · exact src64node_116.trans (by decide)
    · exact src64node_117.trans (by decide)
  · decide
theorem src64node_391 : mnWithIdentity hookRowDimension [11,10,8,7,6,4,4,3,1,1,1,1,1] [2] = (-53007681969516271431814891936425000) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,4,4,3,1,1,1,1,1],139064687920026493472939473582200000),([11,10,8,7,4,4,4,3,1,1,1,1,1],129574333703261996833325291400150000),([11,10,8,7,6,3,3,3,1,1,1,1,1],129574333703261996833325291400150000),([11,10,8,7,6,4,4,1,1,1,1,1,1],88022524393824333513148050102000000),([11,10,8,7,6,4,4,3,1,1,1],280094894283367098417902415620625000)])
  · intro w hw
    have he : sparseLower [11,10,8,7,6,4,4,3,1,1,1,1,1] ([11,10,8,7,6,4,4,3,1,1,1,1,1].sum - 2) = {[11,8,8,7,6,4,4,3,1,1,1,1,1],[11,10,8,7,4,4,4,3,1,1,1,1,1],[11,10,8,7,6,3,3,3,1,1,1,1,1],[11,10,8,7,6,4,4,1,1,1,1,1,1],[11,10,8,7,6,4,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_74.trans (by decide)
    · exact src64node_99.trans (by decide)
    · exact src64node_116.trans (by decide)
    · exact src64node_120.trans (by decide)
    · exact src64node_121.trans (by decide)
  · decide
theorem src64node_392 : mnWithIdentity hookRowDimension [11,10,8,7,6,4,4,3,2,2,1] [2] = 15042690348193721719543631343750000 := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,4,4,3,2,2,1],274378671951053484164475835710000000),([11,10,8,7,4,4,4,3,2,2,1],248204390745196408372469917171875000),([11,10,8,7,6,3,3,3,2,2,1],227445478064689072399499705917500000),([11,10,8,7,6,4,4,3,1,1,1],280094894283367098417902415620625000)])
  · intro w hw
    have he : sparseLower [11,10,8,7,6,4,4,3,2,2,1] ([11,10,8,7,6,4,4,3,2,2,1].sum - 2) = {[11,8,8,7,6,4,4,3,2,2,1],[11,10,8,7,4,4,4,3,2,2,1],[11,10,8,7,6,3,3,3,2,2,1],[11,10,8,7,6,4,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact src64node_75.trans (by decide)
    · exact src64node_100.trans (by decide)
    · exact src64node_117.trans (by decide)
    · exact src64node_121.trans (by decide)
  · decide
theorem src64node_393 : mnWithIdentity hookRowDimension [11,10,8,7,6,4,4,3,2,2,1,1,1] [2] = (-19719475858047452579299067670810000000) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,4,4,3,2,2,1,1,1],16168083172416322842051139885502400000),([11,10,8,7,4,4,4,3,2,2,1,1,1],14378784479826267505738903509965625000),([11,10,8,7,6,3,3,3,2,2,1,1,1],12883390893924335685142057544929200000),([11,10,8,7,6,4,4,3,1,1,1,1,1],12517385470801485239541430910130075000),([11,10,8,7,6,4,4,3,2,2,1],24865567145564222002405622611218750000)])
  · intro w hw
    have he : sparseLower [11,10,8,7,6,4,4,3,2,2,1,1,1] ([11,10,8,7,6,4,4,3,2,2,1,1,1].sum - 2) = {[11,8,8,7,6,4,4,3,2,2,1,1,1],[11,10,8,7,4,4,4,3,2,2,1,1,1],[11,10,8,7,6,3,3,3,2,2,1,1,1],[11,10,8,7,6,4,4,3,1,1,1,1,1],[11,10,8,7,6,4,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_76.trans (by decide)
    · exact src64node_101.trans (by decide)
    · exact src64node_118.trans (by decide)
    · exact src64node_122.trans (by decide)
    · exact src64node_124.trans (by decide)
  · decide
theorem src64node_394 : mnWithIdentity hookRowDimension [11,10,8,7,6,6,2,2,2,2,1,1,1] [2] = (-172119027984045642454604299650000000) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,6,2,2,2,2,1,1,1],277202224016410350479520608910000000),([11,10,8,7,5,5,2,2,2,2,1,1,1],1075743924900285265341276872812500000),([11,10,8,7,6,4,2,2,2,2,1,1,1],1497862284852893070286763037450000000),([11,10,8,7,6,6,2,2,1,1,1,1,1],401350278890070066269145480547500000),([11,10,8,7,6,6,2,2,2,2,1],470089333062993731610465592650000000)])
  · intro w hw
    have he : sparseLower [11,10,8,7,6,6,2,2,2,2,1,1,1] ([11,10,8,7,6,6,2,2,2,2,1,1,1].sum - 2) = {[11,8,8,7,6,6,2,2,2,2,1,1,1],[11,10,8,7,5,5,2,2,2,2,1,1,1],[11,10,8,7,6,4,2,2,2,2,1,1,1],[11,10,8,7,6,6,2,2,1,1,1,1,1],[11,10,8,7,6,6,2,2,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_77.trans (by decide)
    · exact src64node_108.trans (by decide)
    · exact src64node_119.trans (by decide)
    · exact src64node_127.trans (by decide)
    · exact src64node_129.trans (by decide)
  · decide
theorem src64node_395 : mnWithIdentity hookRowDimension [11,10,8,7,6,6,4,1,1,1,1,1,1] [2] = 4256034146514583158877488136800000 := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,6,4,1,1,1,1,1,1],25016927985613231630052603713200000),([11,10,8,7,5,5,4,1,1,1,1,1,1],81928657320405725808391646633400000),([11,10,8,7,6,4,4,1,1,1,1,1,1],88022524393824333513148050102000000),([11,10,8,7,6,6,2,1,1,1,1,1,1],30227515245131982662482160062500000),([11,10,8,7,6,6,4,1,1,1,1],57082276157649238838413679107500000)])
  · intro w hw
    have he : sparseLower [11,10,8,7,6,6,4,1,1,1,1,1,1] ([11,10,8,7,6,6,4,1,1,1,1,1,1].sum - 2) = {[11,8,8,7,6,6,4,1,1,1,1,1,1],[11,10,8,7,5,5,4,1,1,1,1,1,1],[11,10,8,7,6,4,4,1,1,1,1,1,1],[11,10,8,7,6,6,2,1,1,1,1,1,1],[11,10,8,7,6,6,4,1,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_78.trans (by decide)
    · exact src64node_109.trans (by decide)
    · exact src64node_120.trans (by decide)
    · exact src64node_126.trans (by decide)
    · exact src64node_131.trans (by decide)
  · decide
theorem src64node_396 : mnWithIdentity hookRowDimension [11,10,8,7,6,6,4,3,1,1,1] [2] = 77948486349731103455816998781250000 := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,6,4,3,1,1,1],90469623297312344056185792703125000),([11,10,8,7,5,5,4,3,1,1,1],274378671951053484164475835710000000),([11,10,8,7,6,4,4,3,1,1,1],280094894283367098417902415620625000),([11,10,8,7,6,6,4,1,1,1,1],57082276157649238838413679107500000),([11,10,8,7,6,6,4,3,1],75319635437544093692209052940000000)])
  · intro w hw
    have he : sparseLower [11,10,8,7,6,6,4,3,1,1,1] ([11,10,8,7,6,6,4,3,1,1,1].sum - 2) = {[11,8,8,7,6,6,4,3,1,1,1],[11,10,8,7,5,5,4,3,1,1,1],[11,10,8,7,6,4,4,3,1,1,1],[11,10,8,7,6,6,4,1,1,1,1],[11,10,8,7,6,6,4,3,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_79.trans (by decide)
    · exact src64node_110.trans (by decide)
    · exact src64node_121.trans (by decide)
    · exact src64node_131.trans (by decide)
    · exact src64node_133.trans (by decide)
  · decide
theorem src64node_397 : mnWithIdentity hookRowDimension [11,10,8,7,6,6,4,3,1,1,1,1,1] [2] = (-1921384827194367174393242491002000000) := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,6,4,3,1,1,1,1,1],4134964057512169235378169885114375000),([11,10,8,7,5,5,4,3,1,1,1,1,1],12328885974497189369023305983929500000),([11,10,8,7,6,4,4,3,1,1,1,1,1],12517385470801485239541430910130075000),([11,10,8,7,6,6,4,1,1,1,1,1,1],2345074814729535320541495963376800000),([11,10,8,7,6,6,4,3,1,1,1],8589923195740367600831033265693750000)])
  · intro w hw
    have he : sparseLower [11,10,8,7,6,6,4,3,1,1,1,1,1] ([11,10,8,7,6,6,4,3,1,1,1,1,1].sum - 2) = {[11,8,8,7,6,6,4,3,1,1,1,1,1],[11,10,8,7,5,5,4,3,1,1,1,1,1],[11,10,8,7,6,4,4,3,1,1,1,1,1],[11,10,8,7,6,6,4,1,1,1,1,1,1],[11,10,8,7,6,6,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_80.trans (by decide)
    · exact src64node_111.trans (by decide)
    · exact src64node_122.trans (by decide)
    · exact src64node_132.trans (by decide)
    · exact src64node_135.trans (by decide)
  · decide
theorem src64node_398 : mnWithIdentity hookRowDimension [11,10,8,7,6,6,4,3,2,2] [2] = 362938812066412938183064228992000000 := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,6,4,3,2,2],624708430269313269847599304152480000),([11,10,8,7,5,5,4,3,2,2],1829816510834831896672948821168000000),([11,10,8,7,6,4,4,3,2,2],1837377736086215499551762659272000000),([11,10,8,7,6,6,4,3,1,1],930938052950349186439559747364480000),([11,10,8,7,6,6,4,3,2],661607209496065251896210834100000000)])
  · intro w hw
    have he : sparseLower [11,10,8,7,6,6,4,3,2,2] ([11,10,8,7,6,6,4,3,2,2].sum - 2) = {[11,8,8,7,6,6,4,3,2,2],[11,10,8,7,5,5,4,3,2,2],[11,10,8,7,6,4,4,3,2,2],[11,10,8,7,6,6,4,3,1,1],[11,10,8,7,6,6,4,3,2]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_81.trans (by decide)
    · exact src64node_112.trans (by decide)
    · exact src64node_123.trans (by decide)
    · exact src64node_134.trans (by decide)
    · exact src64node_137.trans (by decide)
  · decide
theorem src64node_399 : mnWithIdentity hookRowDimension [11,10,8,7,6,6,4,3,2,2,1] [2] = 0 := by
  apply mnWithIdentity_node (V := [([11,8,8,7,6,6,4,3,2,2,1],8589923195740367600831033265693750000),([11,10,8,7,5,5,4,3,2,2,1],24865567145564222002405622611218750000),([11,10,8,7,6,4,4,3,2,2,1],24865567145564222002405622611218750000),([11,10,8,7,6,6,4,3,1,1,1],8589923195740367600831033265693750000)])
  · intro w hw
    have he : sparseLower [11,10,8,7,6,6,4,3,2,2,1] ([11,10,8,7,6,6,4,3,2,2,1].sum - 2) = {[11,8,8,7,6,6,4,3,2,2,1],[11,10,8,7,5,5,4,3,2,2,1],[11,10,8,7,6,4,4,3,2,2,1],[11,10,8,7,6,6,4,3,1,1,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact src64node_82.trans (by decide)
    · exact src64node_113.trans (by decide)
    · exact src64node_124.trans (by decide)
    · exact src64node_135.trans (by decide)
  · decide
end KiwiLean.S0047
