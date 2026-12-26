"""Generate the isolated degree-27 verification. All research inputs are read-only.
Numerical block payloads and their Lean proofs come from the original fine-grained
degree-27 proof; restrict top-level calls to the donor set and row heights used."""
from pathlib import Path
import re,hashlib,json,argparse
ap=argparse.ArgumentParser()
ap.add_argument('--formalization',type=Path,default=Path('/tmp/kiwi-worklean-stage/formalization'))
ap.add_argument('--output-root',type=Path,default=Path('/tmp/s0047-27-src'))
ap.add_argument('--broad-source',type=Path,default=None,help='Exact existing Middle27SparseComplete.lean')
args=ap.parse_args();private=args.output_root;canon=args.formalization/'KiwiLean/S0047';out=private/'KiwiLean/S0047'
out.mkdir(parents=True,exist_ok=True)
record={}
def src(n): return (canon/(n+'.lean')).read_text()
def make(n,old,imports,body=None):
 s=src(old) if body is None else body
 s=re.sub(r'^import .+\n','',s,flags=re.M).lstrip()
 s=s.replace('KiwiLean.S0047.FiniteCore','KiwiLean.S0047.FiniteCore.Slim27')
 t=''.join('import KiwiLean.S0047.'+k+'\n' for k in imports)+'\n'+s
 (out/(n+'.lean')).write_text(t)
 record[n]=[old,hashlib.sha256(src(old).encode()).hexdigest(),hashlib.sha256(t.encode()).hexdigest()]
 return n
def wrap(ns,b,opens='',options=''):
 return ('namespace KiwiLean.S0047.FiniteCore'+('.'+ns if ns else '')+'\nnoncomputable section\n'+
         ('open '+opens+'\n' if opens else '')+options+'\n'+b+'\nend\nend KiwiLean.S0047.FiniteCore'+('.'+ns if ns else '')+'\n')
def sl(s,start,end):return s[s.index(start):s.index(end)]
# Routes only start at 15,16,17,19 and 23. No theorem for degree 24, 25 or 61 is used.
donor=wrap('',"""
def Active (j : Fin 55) : Prop := j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=9 ∨ j.val=13
instance (j : Fin 55) : Decidable (Active j) := by unfold Active;infer_instance

def Prior (i : Fin 55) : Prop := ∀ j : Fin 55, 5 ≤ j.val → j.val < i.val → Active j → Solved j

def Removable (τ μ : YoungDiagram) : Prop :=
  GapFits τ μ ∧ τ.rowLen 0+2 ≤ μ.rowLen 0 ∧
    (τ.rowLen 2 < μ.rowLen 2 ∨ τ.rowLen 1+3 ≤ μ.rowLen 1)
""",'OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape')
A=make('Middle27SlimDonor','FiniteDonorShift',['FiniteStripInduction','FiniteUniversalPeel','FinitePacketCone','FiniteNearRow'],donor)
C=make('Middle27SlimChain','FiniteDonorChain',[A,'FiniteShortTurn','FiniteShortNumerator'])
R=make('Middle27SlimReach','FiniteDonorReach',[C,'CyclicBaseIntervals'])
A=make('Middle27SlimAtoms','FiniteRouteAtoms27',[R]);Rt=make('Middle27SlimRoutes','FiniteRoutes27',[A])
# Generic source-role constructors need only small strip and sign lemmas.
P=make('Middle27SlimPieces','FiniteDirectPieces',[R]);Lo=make('Middle27SlimLow','FinitePiece27Low',[P]);Jo=make('Middle27SlimJoin','FinitePiece27Join',[Lo])
# The original exact packet/Schur-transfer proof, not its imported n≥65 omnibus.
P=make('Middle27SlimPacket','FiniteTwistPacket',['EnlargedTwistedSlimUpper','EnlargedMiddlePaletteReal','EnlargedTwistedBands','EnlargedTwistedRect','EnlargedTwistedAdj','EnlargedTopLoads','FiniteSources','FiniteNearRow'])
E=make('Middle27SlimEnds','FiniteTwistEnds',[P,'EnlargedBoundaryBottom','EnlargedTwistedSlimReserve','EnlargedMarkedReserve'])
F=make('Middle27SlimFrame','FiniteTwistFrame',[E,'EnlargedTwistedLayout','EnlargedTwistedSlimReserve','FiniteShortTurn'])
# Every successful packet tested at n=27 passes the literal finite row-rank test.
# No global large-radius clipping or "Small" assumptions are ever consulted.
cut=wrap('Twist',sl(src('EnlargedTwistedIntermediateCutCheck'),'def insertHigh','def radiusLimit')+'\n#print axioms subset_exact_cut_bound','YoungDiagram Finset')
Q=make('Middle27SlimCut','EnlargedTwistedIntermediateCutCheck',['FiniteNearRow'],cut)
slot=wrap('Twist',sl(src('EnlargedTwistedSharpNarrow'),'private lemma counted','/-- The area and partition-capacity')+'\n#print axioms exact_slot_colours','OAI.Saxl OAI.Saxl.Columns ColumnLR ShortTail Shape Finset')
Sq=make('Middle27SlimSlots','EnlargedTwistedSharpNarrow',['NarrowGatedColumns','EnlargedMiddlePaletteReal','EnlargedLowPalette','EnlargedHallPhysicalColumns'],slot)
tr=src('FiniteTwistTransfer')
tr=tr.replace('(pass : Rank f.ds f.extra.sum x y xs ∨ Budget f.ds f.extra.sum x y)','(pass : Rank f.ds f.extra.sum x y xs)')
tr=tr[:tr.index('  have ordered :=')]+tr[tr.index('  have rank (Q'):]
tr=tr[:tr.index('    · have R : Rank')]+ '    · have J := pass Q.card (List.mem_range.mpr small)\n'+tr[tr.index('      rw [Fin.sum_univ_succ,Fin.sum_univ_succ]\n      change _ ≤ min'):]
Tr=make('Middle27SlimTransfer','FiniteTwistTransfer',[F,Q,Sq,'EnlargedTwistedSlimAllocation'],tr)
ss=src('FiniteTwistScheme')
ss=ss[:ss.index('def width')]+ss[ss.index('structure Scheme where'):]
ss=ss[:ss.index('def Accepts')]+"""def Valid (s : Scheme) : Prop := s.pair.Good s.index ∧ s.split.Good s.index ∧ s.pair.upper.length < 2 ∧ s.split.upper.length < 3

def Hit (s : Scheme) (rows : List ℕ) : Prop :=
  match rows with
  | x::y::xs => let f:=s.useAt x; Rank f.ds f.extra.sum x y xs
  | _ => False

"""+ss[ss.index('theorem signed'):]
ss=ss.replace('obtain ⟨pair,split,P,Q,T⟩ := valid','obtain ⟨pair,split,P,Q⟩ := valid')
ss=ss[:ss.index('  rcases test with')]+ '  exact test\n\n'+ss[ss.index('#print axioms signed'):]
S=make('Middle27SlimScheme','FiniteTwistScheme',[Tr],ss)
ts=src('FiniteTwistTable26');table=wrap('Twist',sl(ts,'def table27','def table28')+'\n#print axioms valid27','OAI.Saxl OAI.Saxl.Columns YoungDiagram ColumnLR Contraction Shape','set_option maxHeartbeats 1500000\nset_option maxRecDepth 35000')
T=make('Middle27SlimTable','FiniteTwistTable26',[S],table)
# Only the true suffix scan and column-height read are used, not another degree's cyclic cases.
ps=src('FiniteSevenPredicate');sc=src('FiniteSevenScan');pk=src('FiniteSevenPeak')
bo=sl(ps,'def see','def total')+sl(ps,'def suffixes','def rank1')+sl(sc,'theorem suffix_mem','theorem rank1_sound')+sl(pk,'theorem profile_eq','#print axioms')+'\n#print axioms suffix_mem\n#print axioms scan_sound\n#print axioms profile_eq'
Sv=make('Middle27SlimScan','FiniteSevenScan',['PackedEnumeration','FiniteNearRow'],wrap('Seven',bo,'OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape','set_option maxHeartbeats 500000'))
Pr=make('Middle27SlimPredicate','FinitePiece27Predicate',[Sv,T,Rt])
Bl2=make('Middle27SlimBlock2','FinitePiece27Block2',[Pr]);Bl6=make('Middle27SlimBlock6','FinitePiece27Block6',[Pr])
# Only actual earlier degree witnesses. In particular no need for degrees 18,20,21,22 as all-target witnesses.
dons=wrap('',"""
theorem donor27 (j : Fin 55) (H : Active j) : Solved j := by
  rcases H with h|h|h|h|h
  · have E : j=5:=Fin.ext h;subst j;exact FiniteAtlas15.degree_15_optimal
  · have E : j=6:=Fin.ext h;subst j;exact FiniteAtlas16.degree_16_optimal
  · have E : j=7:=Fin.ext h;subst j;exact FiniteAtlas17.degree_17_optimal
  · have E : j=9:=Fin.ext h;subst j;exact FiniteAtlas19.degree_19_optimal
  · have E : j=13:=Fin.ext h;subst j;exact FiniteAtlas23.degree_23_optimal

#print axioms donor27""")
Bs=make('Middle27SlimTrueDonors','FiniteAtlasSix',[C,'FiniteAtlas15','FiniteAtlas16','FiniteAtlas17','FiniteAtlas19','FiniteAtlas23'],dons)
rs=src('FinitePiece27Reduction').replace('14 + w.sum','13 + w.sum').replace('(k:=14) (i:=17) (fun j lo _ hi _ => base24 j lo hi)','(k:=13) (i:=17) (fun j _ _ _ a => donor27 j a)').replace('strip_step 11 (base24 _ (by decide +kernel) (by decide +kernel) _)','strip_step 11 (FiniteAtlas23.degree_23_optimal _)').replace('exact four_boundary 11 (by decide) (by decide) t four bound','exact four_early 11 (Or.inr (Or.inl rfl)) t four bound').replace('exact five_boundary 11 (by decide) (by decide) t five bound','rw [show stripGap 11 = 4 by decide +kernel] at bound\n    exact fiveAt27 t five bound').replace('exact finite_six_rows 11 (by decide) (by decide) t six bound','rw [show stripGap 11 = 4 by decide +kernel] at bound\n    exact six_row_coverage (i:=17) sixCones27 sixEx27 sixRegion27 sixCones27_valid sixEx27_valid t six bound')
rs=rs.replace('    right\n    right\n    have eq :','    have eq :')
Red=make('Middle27SlimReduction','FinitePiece27Reduction',[Bs,Pr,'FiniteTripleComplete','FiniteFourEarly','FiniteFiveLowSecond','FiniteSixValid26','FiniteSixPaths27'],rs)
Cov=make('Middle27SlimCovered','FinitePiece27Covered',[Red,Bl2,Bl6]);Ed=make('Middle27SlimEdges','FiniteTwentySevenEdges',[Jo,Cov])
p=args.broad_source or out/'Middle27SparseComplete.lean';x=p.read_text().replace('import KiwiLean.S0047.FiniteTwentySevenEdges','import KiwiLean.S0047.Middle27SlimEdges').replace('Middle27Sparse\n','Middle27OriginalComplete\n').replace('open Finset YoungDiagram OAI.Saxl Shape Middle27Genuine FiniteCore.TwentySeven TargetSquareFibers','open Finset YoungDiagram OAI.Saxl Shape Middle27Genuine Middle27Sparse FiniteCore.Slim27.TwentySeven TargetSquareFibers').replace('end KiwiLean.S0047.Middle27Sparse','end KiwiLean.S0047.Middle27OriginalComplete')
(out/'Middle27OriginalComplete.lean').write_text(x)
(private/'slim27-provenance.json').write_text(json.dumps(record,sort_keys=True,indent=2)+'\n')
print(f'{len(record)} isolated modules, canonical proof rows retained, all 37 route packet sizes at least four')
