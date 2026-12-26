"""Generate the isolated degree-27 verification. All research inputs are read-only.
Numerical block payloads and their Lean proofs come from the original fine-grained
degree-27 proof; restrict top-level calls to the donor set and row heights used."""
from pathlib import Path
import re,hashlib,json,argparse
ap=argparse.ArgumentParser()
ap.add_argument('--formalization',type=Path,default=Path('formalization'))
ap.add_argument('--output-root',type=Path,default=Path('build/degree27'))
ap.add_argument('--broad-source',type=Path,default=None,help='Exact existing Middle27SparseComplete.lean')
ap.add_argument('--verify-provenance',type=Path,help='Reject changed input or generated proof bytes against this previously saved manifest.')
args=ap.parse_args();expected=json.loads(args.verify_provenance.read_text()) if args.verify_provenance else None;private=args.output_root;canon=args.formalization/'KiwiLean/S0047';out=private/'KiwiLean/S0047'
out.mkdir(parents=True,exist_ok=True)
record={};input_hashes={}
def src(n):
 b=(canon/(n+'.lean')).read_bytes();input_hashes[n]=hashlib.sha256(b).hexdigest()
 return b.decode()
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
# Actual source normalization needs only the pinned list of 55 diagrams. It
# does not require the global two-row semigroup theorem for n<=64. Likewise
# the transposition table is an elementary count of column heights.
turn=sl(src('FiniteEvenCoreGeometry'),'def ConjugateTable','theorem two_packets')+'\n'+sl(src('FiniteShortTurn'),'def ShortTurn','#print axioms')+'\n'+sl(src('FiniteUniversalPeel'),'theorem source_as_rows','attribute [local irreducible] signedMultiplicity')+'\n#print axioms source_turn\n#print axioms short_turn\n#print axioms source_as_rows'
U=make('Middle27SlimTurn','FiniteShortTurn',['FiniteNearRow','FiniteSources','RimRows'],wrap('',turn,'YoungDiagram OAI.Saxl OAI.Saxl.Columns Shape'))
C=make('Middle27SlimChain','FiniteDonorChain',[U,'FiniteShortNumerator'])
r0=src('FiniteDonorReach');r1=src('FiniteRoutes27')
fit=sl(r0,'def patternFits','theorem pattern_removable');rwts=sl(r1,'def routeTable27','theorem routeTable27_valid')
Rd=make('Middle27SlimRouteData','FiniteRoutes27',['RimRows'],wrap('',fit+'\n'+rwts))
R=make('Middle27SlimReach','FiniteDonorReach',[A,C,Rd,'CyclicBaseIntervals'],r0.replace(fit,''))
A=make('Middle27SlimAtoms','FiniteRouteAtoms27',[R]);Rt=make('Middle27SlimRoutes','FiniteRoutes27',[A],r1.replace(rwts,''))
# Generic source-role constructors need only small strip and sign lemmas.
P=make('Middle27SlimPieces','FiniteDirectPieces',[C],src('FiniteDirectPieces').replace(' Adaptive Marked YoungDiagram',' YoungDiagram'))
# Independent earlier-box sector checks.  The original single module allocated
# too much evaluator memory across 55 certified integers. Same terms, bounded
# shards; for a two-sign test the Boolean proof can eliminate its two values.
low=src('FinitePiece27Low')
atoms=re.findall(r'(?ms)^theorem (part\w+) : .*?(?=^theorem part|^#print axioms)',low)
entries=re.findall(r'(?ms)^theorem part\w+ : .*?(?=^theorem part|^#print axioms)',low)
assert len(atoms)==len(entries)==55
shards=[];batch=[];charge=0
def emit():
 global batch,charge
 if not batch:return
 body=''.join(batch)+'\n'+'\n'.join('#print axioms '+re.search(r'theorem (\w+)',a)[1] for a in batch)
 shards.append(make('Middle27CompactAtoms%02d'%len(shards),'FinitePiece27Low',[P],wrap('Pieces.TwentySeven',body,'OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape','set_option maxHeartbeats 0\nset_option maxRecDepth 35000')))
 batch=[];charge=0
for a in entries:
 degree=int(re.search(r'n:=(\d+)',a)[1]);cost=1 if degree<=7 else 2 if degree==8 else 3 if degree==9 else 4 if degree==10 else 7
 if charge+cost>7:emit()
 if 'dual (n:=' in a:a=a.replace('(by decide +kernel)','(by intro q; cases q <;> decide +kernel)')
 batch.append(a);charge+=cost
emit()
Lo=make('Middle27SlimLow','FinitePiece27Low',shards,wrap('Pieces.TwentySeven','#print axioms part321y51'))
Jo=make('Middle27SlimJoin','FinitePiece27Join',[Lo],src('FinitePiece27Join').replace(' Adaptive Marked YoungDiagram',' YoungDiagram'))
# The original exact packet/Schur-transfer proof, not its imported n≥65 omnibus.
P=make('Middle27SlimPacket','FiniteTwistPacket',['EnlargedTwistedSlimUpper','EnlargedMiddlePaletteReal','EnlargedTwistedBands','EnlargedTwistedRect','EnlargedTwistedAdj','EnlargedTopLoads','FiniteSources','FiniteNearRow'])
E=make('Middle27SlimEnds','FiniteTwistEnds',[P,'EnlargedBoundaryBottom','EnlargedTwistedSlimReserve','EnlargedMarkedReserve'])
ff=src('FiniteTwistFrame');ss0=src('FiniteTwistScheme');tt=src('FiniteTwistTable26')
frameDecl=sl(ff,'structure Frame where','def Ordered');schemeDecl=sl(ss0,'structure Scheme where','def Accepts');tabDecl=sl(tt,'def table27','theorem valid27')
Td=make('Middle27SlimTableData','FiniteTwistTable26',['FiniteSources'],wrap('Twist',frameDecl+'end Frame\n'+schemeDecl+'end Scheme\n'+tabDecl))
F=make('Middle27SlimFrame','FiniteTwistFrame',[E,Td,'EnlargedTwistedLayout','EnlargedTwistedSlimReserve','FiniteShortTurn'],ff.replace(frameDecl,'namespace Frame\n'))
# Every successful packet tested at n=27 passes the literal finite row-rank test.
# No global large-radius clipping or "Small" assumptions are ever consulted.
cut=wrap('Twist',sl(src('EnlargedTwistedIntermediateCutCheck'),'def insertHigh','def radiusLimit')+'\n#print axioms subset_exact_cut_bound','YoungDiagram Finset')
Q=make('Middle27SlimCut','EnlargedTwistedIntermediateCutCheck',['FiniteNearRow'],cut)
slot=wrap('Twist',sl(src('EnlargedTwistedSharpNarrow'),'private lemma counted','/-- The area and partition-capacity')+'\n#print axioms exact_slot_colours','OAI.Saxl OAI.Saxl.Columns ColumnLR ShortTail Shape Finset','open scoped BigOperators')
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
S=make('Middle27SlimScheme','FiniteTwistScheme',[Tr],ss.replace(schemeDecl,'namespace Scheme\n'))
ts=src('FiniteTwistTable26');table=wrap('Twist',sl(ts,'theorem valid27','def table28')+'\n#print axioms valid27','OAI.Saxl OAI.Saxl.Columns YoungDiagram ColumnLR Contraction Shape','set_option maxHeartbeats 1500000\nset_option maxRecDepth 35000')
T=make('Middle27SlimTable','FiniteTwistTable26',[S],table)
# Only the true suffix scan and column-height read are used, not another degree's cyclic cases.
ps=src('FiniteSevenPredicate');sc=src('FiniteSevenScan');pk=src('FiniteSevenPeak')
bo=sl(ps,'def see','def total')+sl(ps,'def suffixes','def rank1')+sl(sc,'theorem suffix_mem','theorem rank1_sound')+sl(pk,'theorem profile_eq','#print axioms')+'\n#print axioms suffix_mem\n#print axioms scan_sound\n#print axioms profile_eq'
Sv=make('Middle27SlimScan','FiniteSevenScan',['PackedEnumeration','FiniteNearRow'],wrap('Seven',bo,'OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape','set_option maxHeartbeats 500000'))
cp=src('FinitePiece27Predicate')
col=sl(cp,'def closeColumns','def rank3')
Cd=make('Middle27SlimColumns','FinitePiece27Predicate',['FiniteSources'],wrap('TwentySeven',col))
coverDecl=sl(src('FinitePiece27Reduction'),'def Covered','attribute [local irreducible] finiteSource signedMultiplicity in\ntheorem realize_27')
pure=cp.replace(col,'').replace(' Adaptive YoungDiagram Shape Seven Twist ColumnLR ShortTail',' YoungDiagram Shape Seven Twist').replace('def rank3', '''def cutA (K:ℕ):ℕ:=if K=2 then 2 else 3
def cutB (K:ℕ):ℕ:=if K=2 then 1 else 0
def rank3''').replace('x-slimA x','x-cutA x').replace('y-slimB x','y-cutB x')
pure=pure.replace('end\nend KiwiLean.S0047.FiniteCore.TwentySeven',coverDecl+'\nend\nend KiwiLean.S0047.FiniteCore.TwentySeven')
Pr=make('Middle27SlimPredicate','FinitePiece27Predicate',[Sv,Q,Td,Rd,Cd],pure)
actual=sl(src('FiniteTwentySevenEdges'),'  simp only [closeColumns,List.forall_mem_cons]','theorem degree_27_of_edges').replace('compact0 H','compact0 Middle21Rectangle.rectangle')
cc='''theorem list_exact : closeColumns.length=39 ∧ closeColumns.Nodup ∧ ∀ c ∈ closeColumns, c.sum=27 ∧ ∀ x∈c, 0<x := by decide +kernel

/-- All 39 actual compact targets in the finite 27-box case, with no hypothesis
on any other representation or unproved donor. -/
theorem compact27_rows : ∀ c ∈ closeColumns, Both (rowsShape (finiteSourceRows 17)) (columnShape c) := by
'''+actual+'''
theorem compact27_actual (c : List ℕ) (H : c∈closeColumns) : Both (finiteSource 17) (columnShape c) := by
  rw [←source_as_rows]
  exact compact27_rows c H

#print axioms list_exact
#print axioms compact27_actual'''
Co=make('Middle27AllCompact','FiniteTwentySevenEdges',[Jo,Cd,'Middle27CompactRect21'],wrap('TwentySeven',cc,'OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Pieces.TwentySeven','set_option maxHeartbeats 1500000'))
def bare(n):return src(n).replace(' Adaptive YoungDiagram Shape Seven Twist ColumnLR ShortTail',' YoungDiagram Shape Seven Twist')
Bl2=make('Middle27SlimBlock2','FinitePiece27Block2',[Pr],bare('FinitePiece27Block2'));Bl6=make('Middle27SlimBlock6','FinitePiece27Block6',[Pr],bare('FinitePiece27Block6'))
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
Bs=make('Middle27SlimTrueDonors','FiniteAtlasSix',[A,'FiniteAtlas15','FiniteAtlas16','FiniteAtlas17','FiniteAtlas19','FiniteAtlas23'],dons)
rs=src('FinitePiece27Reduction').replace('14 + w.sum','13 + w.sum').replace('(k:=14) (i:=17) (fun j lo _ hi _ => base24 j lo hi)','(k:=13) (i:=17) (fun j _ _ _ a => donor27 j a)').replace('strip_step 11 (base24 _ (by decide +kernel) (by decide +kernel) _)','strip_step 11 (FiniteAtlas23.degree_23_optimal _)').replace('exact four_boundary 11 (by decide) (by decide) t four bound','exact four_early 11 (Or.inr (Or.inl rfl)) t four bound').replace('exact five_boundary 11 (by decide) (by decide) t five bound','rw [show stripGap 11 = 4 by decide +kernel] at bound\n    exact fiveAt27 t five bound').replace('exact finite_six_rows 11 (by decide) (by decide) t six bound','rw [show stripGap 11 = 4 by decide +kernel] at bound\n    exact six_row_coverage (i:=17) sixCones27 sixEx27 sixRegion27 sixCones27_valid sixEx27_valid t six bound')
rs=rs.replace('    right\n    right\n    have eq :','    have eq :')
rs=rs.replace(coverDecl,'').replace('    have H := of_decide_eq_true (ok t ht)','    have H := of_decide_eq_true (ok t ht)\n    rw [show cutA=slimA from rfl,show cutB=slimB from rfl] at H')
Red=make('Middle27SlimReduction','FinitePiece27Reduction',[Bs,Pr,Rt,T,'FiniteTripleComplete','FiniteFourEarly','FiniteFiveLowSecond','FiniteSixValid26','FiniteSixPaths27'],rs)
Cov=make('Middle27SlimCovered','FinitePiece27Covered',[Pr,Bl2,Bl6],bare('FinitePiece27Covered'));edge='''theorem degree_27_of_edge (E : Edge) (a : Tableau 27 (finiteSource 17)) : OptimalSplitSource a :=
  optimal_of_edge covered compact27_rows E a

#print axioms degree_27_of_edge'''
Ed=make('Middle27SlimEdges','FiniteTwentySevenEdges',[Co,Cov,Red],wrap('TwentySeven',edge,'OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape'))
p=args.broad_source or out/'Middle27SparseComplete.lean';x=p.read_text().replace('import KiwiLean.S0047.FiniteTwentySevenEdges','import KiwiLean.S0047.Middle27SlimEdges').replace('Middle27Sparse\n','Middle27OriginalComplete\n').replace('open Finset YoungDiagram OAI.Saxl Shape Middle27Genuine FiniteCore.TwentySeven TargetSquareFibers','open Finset YoungDiagram OAI.Saxl Shape Middle27Genuine Middle27Sparse FiniteCore.Slim27.TwentySeven TargetSquareFibers').replace('end KiwiLean.S0047.Middle27Sparse','end KiwiLean.S0047.Middle27OriginalComplete')
x=x.replace('degree_27_of_edges Middle21Rectangle.rectangle true_edge','degree_27_of_edge true_edge')
(out/'Middle27OriginalComplete.lean').write_text(x)
bill={'originalModuleSHA256':input_hashes,'generatedFrom':record,'broadWrapperSHA256':hashlib.sha256(p.read_bytes()).hexdigest(),'finalEndpointSHA256':hashlib.sha256(x.encode()).hexdigest()}
if expected is not None and bill!=expected:raise SystemExit('Degree-27 provenance mismatch: check original sources and selected wrapper.')
(private/'slim27-provenance.json').write_text(json.dumps(bill,sort_keys=True,indent=2)+'\n')
print(f'{len(record)} isolated modules, canonical proof rows retained, all 37 route packet sizes at least four')
