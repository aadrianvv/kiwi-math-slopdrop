"""Generate concrete bounded S27 certificate replay; no new axioms, no native_decide."""
import argparse,ast,collections,functools,hashlib,json,re
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--worktree',required=True,type=Path);a=p.parse_args();d=a.worktree/'KiwiLean/S0047';T=json.loads((a.worktree/'optimized-446-routes-independent.json').read_text());N=len(T['nodes']);W=24;B=(N+W-1)//W
code={};base='KiwiLean.S0047.';ns='KiwiLean.S0047.FiniteCore.Slim27.SignedPacket.Live27'
def out(n,deps,body,close=True):
 code[n]=''.join(f'import {base}{q}\n' for q in sorted(set(deps)))+f'namespace {ns}\nnoncomputable section\nopen OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape\nset_option maxHeartbeats 1500000\nset_option maxRecDepth 35000\n'+body+'\nend\nend '+ns+'\n';(d/(n+'.lean')).write_text(code[n])
def L(u):return '['+','.join(map(str,u))+']'
def b(x):return 'true' if x else 'false'
def tr(u):return tuple(sum(y>x for y in u) for x in range(max(u,default=0)))
def can(u):return min(u,tr(u))
def spine(m,prop,args):
 # The concrete indexed type is applied at each exact successor; no table equality over arbitrary inputs is assumed.
 e=lambda var,off:var+'.succ'*off
 body=f'(fun k : Fin 0 => Fin.elim0 k)'
 for j in reversed(range(m)):body=f'(Fin.cases (motive := fun k : Fin {m-j} => '+prop(e('k',j))+f') {args[j]} {body})'
 return body
def imeta(key):return T['nodes'][key]
D=T['nodes'];leaves=[z for z in D if z['kind']=='direct'];M=len(leaves);li={z['id']:i for i,z in enumerate(leaves)}
anchor={}
for f in d.glob('Middle27CompactAtoms*.lean'):
 for name,s,y in re.findall(r'theorem (\w+) : Both \(rowsShape (\[[0-9,]+\])\) \(columnShape (\[[0-9,]+\])\)',f.read_text()):
  u=tuple(ast.literal_eval(s));z=tuple(ast.literal_eval(y));anchor[can(u),z]=(f.stem,name,u)
LF='Middle27PacketLeafData';lim=12
def chunkperm(n,fn,lo,hi):
 if hi-lo==1:return fn(lo)
 k=(lo+hi)//2
 return f'(if i < {n*k} then {chunkperm(n,fn,lo,k)} else {chunkperm(n,fn,k,hi)})'
def row(z):return f'⟨{L(z["source"])},{L(z["columns"])},{b(z["symmetric"])}⟩'
aug='';chunks=(M+lim-1)//lim
for j in range(chunks):aug+=f'def leafBlock{j} : Array Row := #[\n'+',\n'.join(row(z) for z in leaves[j*lim:(j+1)*lim])+'\n]\n'
aug+=f'def physicalLeaf (i : ℕ) : Row := '+chunkperm(lim,lambda j:f'leafBlock{j}[i-{j*lim}]!',0,chunks)+'\n'
out(LF,['Middle27SignedPacketKernel'],aug)
# Direct leaf proof shards use small actual integer costs, column parity, or a previous double-occurrence proof.
leafkeys=[];binfiles=[]
for i,z in enumerate(leaves):
 u=tuple(z['source']);c=tuple(z['columns']);q=b(z['symmetric']);F=anchor.get((can(u),c));n=sum(u)
 if F:
  mod,name,u0=F;step='  exact orient_occurs (u:='+L(u0)+') (by decide +kernel) (Pieces.TwentySeven.'+name+' '+q+')';deps=[mod];kind='known'
 elif len(c)==1:
  d0=sum(1 for j,h in enumerate(u) if j<h);step=f'  exact actual_column_sign {L(u)} {n} {d0} {q} (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)';deps=['Middle27SignedDiagonalTest'];kind='column'
 else:
  step=f'  exact explicit_signed_atom (n:={n}) {L(u)} {L(c)} {L(tr(c))} {q} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)';deps=[];kind='direct'
 lemma=f'theorem signedLeaf{i} : (physicalLeaf {i}).Real := by\n  change Occurs (rowsShape {L(u)}) (columnShape {L(c)}) {q}\n'+step+'\n'
 leafkeys.append((i,kind,n,[LF]+deps,lemma))
# Put the largest remaining real cost into distinct small native files.
buckets=[]
for i,k,n,deps,lemma in sorted(leafkeys,key=lambda t:(t[1],t[2],t[0])):
 size=5 if k!='direct' or n<=8 else (3 if n<=10 else 1)
 if not buckets or buckets[-1][0]!=k or len(buckets[-1][1])>=size:buckets.append((k,[]))
 buckets[-1][1].append((i,deps,lemma))
for j,(k,es) in enumerate(buckets):
 nm=f'Middle27PacketLeafChecks{j:02d}';deps=sum((list(x[1]) for x in es),[]);body='\n'.join(x[2] for x in es)+'\n#print axioms signedLeaf'+str(es[-1][0])+'\n';out(nm,deps,body);binfiles.append(nm)
LFall='Middle27AllActualPacketLeaves';term=spine(M,lambda k:'(physicalLeaf ('+k+').val).Real',[f'signedLeaf{j}' for j in range(M)])
out(LFall,binfiles,'theorem every_signed_leaf (i : Fin '+str(M)+') : (physicalLeaf i.val).Real :=\n  '+term+' i\n#print axioms every_signed_leaf\n')
# Normalize repeated arrays in bounded chunks; proof about an index touches only the selected small physical array.
def cell(z):
 k=z['id'];a=row(z)
 if z['kind']=='direct':op=f'.leaf {li[k]}'
 else:op=f'.join ⟨{z["left"]},{z["right"]},{L(z["actualLeftSource"])},{L(z["actualRightSource"])}⟩'
 return f'({a},{op})'
bundles=[]
for j in range(0,B,5):
 nm=f'Middle27PacketStore{j//5:02d}';x=''
 for k in range(j,min(j+5,B)):x+=f'def physicalBlock{k} : Array Cell := #[\n'+',\n'.join(cell(z) for z in D[k*W:(k+1)*W])+'\n]\n'
 out(nm,['Middle27SignedCellVerifier'],x);bundles.append(nm)
mapNm='Middle27PacketTableLookup'
out(mapNm,bundles+[LF],f'def physicalCell (i : ℕ) : Cell :=\n  '+chunkperm(W,lambda j:f'physicalBlock{j}[i-{j*W}]!',0,B)+'\n'+f'def pass (i : ℕ) : Bool := validCell physicalCell physicalLeaf {M} i\n')
checks=[]
for j in range(0,B,2):
 nm=f'Middle27PacketShapeChecks{j//2:02d}';body=''
 for k in range(j,min(j+2,B)):body+=f'theorem shapeCheck{k} : block {W} {N} {k} pass = true := by decide +kernel\n'
 body+='#print axioms shapeCheck'+str(j)+'\n';out(nm,[mapNm],body);checks.append(nm)
ts=spine(B,lambda k:f'block {W} {N} ('+k+').val pass = true',[f'shapeCheck{j}' for j in range(B)])
out('Middle27PacketAllCells',checks+[LFall],f'theorem allShapeChecks (i : Fin {B}) : block {W} {N} i.val pass = true :=\n  '+ts+' i\n'+f'theorem all_actual_cells (i : ℕ) (bound : i<{N}) : (physicalCell i).1.Real :=\n  cells_sound physicalCell physicalLeaf (fun j hj => every_signed_leaf ⟨j,hj⟩)\n    (blocks_cover (by decide : 0 < {W}) (by decide : {N} ≤ {B}*{W}) pass allShapeChecks) i bound\n#print axioms all_actual_cells\n')
root={'rawTableNodeCount':N,'trueLeaves':M,'binaryJoins':N-M,'nativeBlocks':B,'newSources':{n:hashlib.sha256(s.encode()).hexdigest() for n,s in sorted(code.items())},'leafShards':binfiles,'storeShards':bundles,'checkShards':checks}
(a.worktree/'signed446-lean-graph.json').write_text(json.dumps(root,sort_keys=True,indent=2)+'\n')
print(f'{M} signed leaves in {len(binfiles)} native shards; {N-M} shape/sign joins; {B} bounded numerical blocks, {len(code)} total reusable source files. A separate final binder selects original 446 positions.')
