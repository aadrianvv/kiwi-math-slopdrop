import KiwiLean.S0047.FiniteAtlas25Block0
import KiwiLean.S0047.FiniteAtlas25Block1
import KiwiLean.S0047.FiniteAtlas25Block2
import KiwiLean.S0047.FiniteAtlas25Block3
import KiwiLean.S0047.FiniteAtlas25Block4
import KiwiLean.S0047.FiniteAtlas25Block5
import KiwiLean.S0047.FiniteAtlas25Block6
import KiwiLean.S0047.FiniteAtlas25Block7
namespace KiwiLean.S0047.FiniteAtlas25
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem cover : quickPartitionRows 25 25 = rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21 ++ rows22 ++ rows23 ++ rows24 ++ rows25 ++ rows26 ++ rows27 ++ rows28 ++ rows29 ++ rows30 ++ rows31 ++ rows32 ++ rows33 ++ rows34 ++ rows35 ++ rows36 ++ rows37 ++ rows38 ++ rows39 ++ rows40 ++ rows41 ++ rows42 ++ rows43 ++ rows44 ++ rows45 ++ rows46 ++ rows47 ++ rows48 ++ rows49 ++ rows50 ++ rows51 ++ rows52 ++ rows53 ++ rows54 ++ rows55 ++ rows56 ++ rows57 ++ rows58 ++ rows59 ++ rows60 ++ rows61 ++ rows62 ++ rows63 ++ rows64 ++ rows65 ++ rows66 ++ rows67 ++ rows68 ++ rows69 ++ rows70 ++ rows71 ++ rows72 ++ rows73 ++ rows74 ++ rows75 ++ rows76 ++ rows77 ++ rows78 ++ rows79 ++ rows80 ++ rows81 ++ rows82 ++ rows83 ++ rows84 ++ rows85 ++ rows86 ++ rows87 ++ rows88 ++ rows89 ++ rows90 ++ rows91 ++ rows92 ++ rows93 ++ rows94 ++ rows95 ++ rows96 ++ rows97 ++ rows98 ++ rows99 ++ rows100 ++ rows101 ++ rows102 ++ rows103 ++ rows104 ++ rows105 ++ rows106 ++ rows107 ++ rows108 ++ rows109 ++ rows110 ++ rows111 ++ rows112 ++ rows113 ++ rows114 ++ rows115 ++ rows116 ++ rows117 ++ rows118 ++ rows119 ++ rows120 ++ rows121 ++ rows122 ++ rows123 ++ rows124 ++ rows125 ++ rows126 ++ rows127 ++ rows128 ++ rows129 ++ rows130 ++ rows131 ++ rows132 ++ rows133 := by decide +kernel

theorem source_all : (quickPartitionRows 25 25).all sourceCheck = true := by
  rw [cover]
  simp only [List.all_append,src0,src1,src2,src3,src4,src5,src6,src7,src8,src9,src10,src11,src12,src13,src14,src15,src16,src17,src18,src19,src20,src21,src22,src23,src24,src25,src26,src27,src28,src29,src30,src31,src32,src33,src34,src35,src36,src37,src38,src39,src40,src41,src42,src43,src44,src45,src46,src47,src48,src49,src50,src51,src52,src53,src54,src55,src56,src57,src58,src59,src60,src61,src62,src63,src64,src65,src66,src67,src68,src69,src70,src71,src72,src73,src74,src75,src76,src77,src78,src79,src80,src81,src82,src83,src84,src85,src86,src87,src88,src89,src90,src91,src92,src93,src94,src95,src96,src97,src98,src99,src100,src101,src102,src103,src104,src105,src106,src107,src108,src109,src110,src111,src112,src113,src114,src115,src116,src117,src118,src119,src120,src121,src122,src123,src124,src125,src126,src127,src128,src129,src130,src131,src132,src133,Bool.and_true]

theorem norm_all : ((quickPartitionRows 25 25).map (sourceTerm 25 X)).sum = (Nat.factorial 25:ℤ) := by
  rw [cover]
  simp only [List.map_append,List.sum_append,norm0,norm1,norm2,norm3,norm4,norm5,norm6,norm7,norm8,norm9,norm10,norm11,norm12,norm13,norm14,norm15,norm16,norm17,norm18,norm19,norm20,norm21,norm22,norm23,norm24,norm25,norm26,norm27,norm28,norm29,norm30,norm31,norm32,norm33,norm34,norm35,norm36,norm37,norm38,norm39,norm40,norm41,norm42,norm43,norm44,norm45,norm46,norm47,norm48,norm49,norm50,norm51,norm52,norm53,norm54,norm55,norm56,norm57,norm58,norm59,norm60,norm61,norm62,norm63,norm64,norm65,norm66,norm67,norm68,norm69,norm70,norm71,norm72,norm73,norm74,norm75,norm76,norm77,norm78,norm79,norm80,norm81,norm82,norm83,norm84,norm85,norm86,norm87,norm88,norm89,norm90,norm91,norm92,norm93,norm94,norm95,norm96,norm97,norm98,norm99,norm100,norm101,norm102,norm103,norm104,norm105,norm106,norm107,norm108,norm109,norm110,norm111,norm112,norm113,norm114,norm115,norm116,norm117,norm118,norm119,norm120,norm121,norm122,norm123,norm124,norm125,norm126,norm127,norm128,norm129,norm130,norm131,norm132,norm133]
  decide +kernel

theorem target_all : (quickPartitionRows 25 25).all targetCheck = true := by
  rw [cover]
  simp only [List.all_append,trg0,trg1,trg2,trg3,trg4,trg5,trg6,trg7,trg8,trg9,trg10,trg11,trg12,trg13,trg14,trg15,trg16,trg17,trg18,trg19,trg20,trg21,trg22,trg23,trg24,trg25,trg26,trg27,trg28,trg29,trg30,trg31,trg32,trg33,trg34,trg35,trg36,trg37,trg38,trg39,trg40,trg41,trg42,trg43,trg44,trg45,trg46,trg47,trg48,trg49,trg50,trg51,trg52,trg53,trg54,trg55,trg56,trg57,trg58,trg59,trg60,trg61,trg62,trg63,trg64,trg65,trg66,trg67,trg68,trg69,trg70,trg71,trg72,trg73,trg74,trg75,trg76,trg77,trg78,trg79,trg80,trg81,trg82,trg83,trg84,trg85,trg86,trg87,trg88,trg89,trg90,trg91,trg92,trg93,trg94,trg95,trg96,trg97,trg98,trg99,trg100,trg101,trg102,trg103,trg104,trg105,trg106,trg107,trg108,trg109,trg110,trg111,trg112,trg113,trg114,trg115,trg116,trg117,trg118,trg119,trg120,trg121,trg122,trg123,trg124,trg125,trg126,trg127,trg128,trg129,trg130,trg131,trg132,trg133,Bool.and_true]

theorem energy_all (p : Bool) : energy (quickClassCatalogue 25) (classSize 25) (twiceSignedRow p X) = U p := by
  rw [class_energy_ordered,cover]
  cases p
  · simp only [List.map_append,List.sum_append,neg0,neg1,neg2,neg3,neg4,neg5,neg6,neg7,neg8,neg9,neg10,neg11,neg12,neg13,neg14,neg15,neg16,neg17,neg18,neg19,neg20,neg21,neg22,neg23,neg24,neg25,neg26,neg27,neg28,neg29,neg30,neg31,neg32,neg33,neg34,neg35,neg36,neg37,neg38,neg39,neg40,neg41,neg42,neg43,neg44,neg45,neg46,neg47,neg48,neg49,neg50,neg51,neg52,neg53,neg54,neg55,neg56,neg57,neg58,neg59,neg60,neg61,neg62,neg63,neg64,neg65,neg66,neg67,neg68,neg69,neg70,neg71,neg72,neg73,neg74,neg75,neg76,neg77,neg78,neg79,neg80,neg81,neg82,neg83,neg84,neg85,neg86,neg87,neg88,neg89,neg90,neg91,neg92,neg93,neg94,neg95,neg96,neg97,neg98,neg99,neg100,neg101,neg102,neg103,neg104,neg105,neg106,neg107,neg108,neg109,neg110,neg111,neg112,neg113,neg114,neg115,neg116,neg117,neg118,neg119,neg120,neg121,neg122,neg123,neg124,neg125,neg126,neg127,neg128,neg129,neg130,neg131,neg132,neg133,U]
    decide +kernel
  · simp only [List.map_append,List.sum_append,pos0,pos1,pos2,pos3,pos4,pos5,pos6,pos7,pos8,pos9,pos10,pos11,pos12,pos13,pos14,pos15,pos16,pos17,pos18,pos19,pos20,pos21,pos22,pos23,pos24,pos25,pos26,pos27,pos28,pos29,pos30,pos31,pos32,pos33,pos34,pos35,pos36,pos37,pos38,pos39,pos40,pos41,pos42,pos43,pos44,pos45,pos46,pos47,pos48,pos49,pos50,pos51,pos52,pos53,pos54,pos55,pos56,pos57,pos58,pos59,pos60,pos61,pos62,pos63,pos64,pos65,pos66,pos67,pos68,pos69,pos70,pos71,pos72,pos73,pos74,pos75,pos76,pos77,pos78,pos79,pos80,pos81,pos82,pos83,pos84,pos85,pos86,pos87,pos88,pos89,pos90,pos91,pos92,pos93,pos94,pos95,pos96,pos97,pos98,pos99,pos100,pos101,pos102,pos103,pos104,pos105,pos106,pos107,pos108,pos109,pos110,pos111,pos112,pos113,pos114,pos115,pos116,pos117,pos118,pos119,pos120,pos121,pos122,pos123,pos124,pos125,pos126,pos127,pos128,pos129,pos130,pos131,pos132,pos133,U]
    decide +kernel


#print axioms target_all
end
end KiwiLean.S0047.FiniteAtlas25
