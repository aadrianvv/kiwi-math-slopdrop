#!/usr/bin/env python3
"""Emit proof terms for the actual two finite signed staircase bases.
Run against the adjacent pinned JSON, with --output <formalization/KiwiLean/S0047>.
This generator is not trusted. Each leaf checks a closed arithmetic Boolean by
kernel reduction; each dependency is a named proof about the exact predecessor.
Outputs only replace files whose names begin with the two generated prefixes.
"""
import argparse,json,collections
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--input',type=Path,default=Path(__file__).with_name('staircase-8-9-cert.json'))
p.add_argument('--output',type=Path,required=True)
p.add_argument('--deck-block',type=int,default=36)
p.add_argument('--cover-block',type=int,default=36)
opt=p.parse_args()
out=opt.output;out.mkdir(parents=True,exist_ok=True)
data=json.loads(opt.input.read_text())
def rows(v): return '['+','.join(map(str,v))+']'
def bit(p): return {1:'true',2:'false'}[p]
def pr(n,imports,body):
 assert n.startswith(('BaseSigned','BaseCover','BaseGeo'))
 text=''.join('import KiwiLean.S0047.'+q+'\n' for q in sorted(set(imports)))
 text+='/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/\n'
 text+='namespace KiwiLean.S0047.BaseCert\nnoncomputable section\nset_option maxHeartbeats 7500000\nset_option maxRecDepth 35000\n'
 (out/(n+'.lean')).write_text(text+body+'\nend\nend KiwiLean.S0047.BaseCert\n')
def cert(m,b): return f'BaseSigned{m}_{b:03d}'
def label(m,i): return f'bs{m}_{i:04d}'
P={};F={}; levels=collections.defaultdict(list)
for m,v,p,r in data['lower']:levels[m].append((tuple(v),p,r))
for m,vs in sorted(levels.items()):
 vs.sort(key=lambda t:(t[0],t[1]))
 for i,(v,p,_) in enumerate(vs):
  k=(m,v,p)
  if k in P:raise ValueError('duplicate node')
  P[k]=label(m,i);F[k]=cert(m,i//opt.deck_block)
for m,vs in sorted(levels.items()):
 for offset in range(0,len(vs),opt.deck_block):
  im={'CyclicBaseBasicSeeds'}; body=''
  for i,(v,p,r) in enumerate(vs[offset:offset+opt.deck_block],offset):
   rid=label(m,i);pv=rows(v);sg=bit(p);rule=r[0];more=r[1:]
   def use(j,old,s):
    key=(j,tuple(old),s);im.add(F[key]);return P[key]
   if rule=='D':
    assert p==1
    term='domCode (by decide) (by decide +kernel) (by decide +kernel)'
   elif rule=='C':
    term=f'columnCode (m:={m}) (by decide) (by decide +kernel) (by decide +kernel)'
   elif rule=='K':
    im.add('CyclicBaseSeeds')
    term=f'kernelCode (m:={m}) (j:={more[0]}) (by decide +kernel) (by decide +kernel) {sg}'
   elif rule=='H':
    term=f'horizontalCode (m:={m-1}) (by decide +kernel) {use(m-1,more[0],p)} (by decide +kernel)'
   elif rule=='B':
    old=more[0];ps=use(m-2,old,1);ng=use(m-2,old,2)
    term=f'fourCode (m:={m-2}) (by decide) (by decide +kernel) (fun | true=>{ps} | false=>{ng}) (by decide +kernel) {sg}'
   else:raise ValueError(r)
   body+=f'theorem {rid} : CodeSupport {m} {pv} {sg} :=\n  {term}\n'
  pr(cert(m,offset//opt.deck_block),im,body)

def do_base(m,T):
 nodes=[]
 def add(t,l,u):
  i=len(nodes);nodes.append(None)
  if t[0]==0:
   a,k=t[1:3]
   A,sa=add(t[3],l,f'(upperCut {u} {a} {k})')
   B,sb=add(t[4],f'(lowerCut {l} {a} {k+1})',u)
   kids=[A,B];size=1+sa+sb
  else:kids=[];size=1
  nodes[i]=t,l,u,kids,size
  return i,size
 add(T,'startLo',f'(fun _=>tri {m})')
 def cl(i):return f'bb{m}_{i:04d}'
 def expr(i):
  t,_,_,child,_=nodes[i];k=t[0]
  if k==0:return f'(.fork {t[1]} {t[2]} {expr(child[0])} {expr(child[1])})'
  if k==1:return f'(.kernel {t[1]} {rows(t[2])} {rows(t[3])})'
  if k==2:return '.critical'
  return f'(.{"one" if k==3 else "four"} {rows(t[1])})'
 def supported(i,im):
  t,_,_,child,_=nodes[i];k=t[0]
  if k==0:return '⟨'+supported(child[0],im)+','+supported(child[1],im)+'⟩'
  if k<=2:return 'True.intro'
  j=m-(1 if k==3 else 2);v=tuple(t[1])
  im.update([F[j,v,1],F[j,v,2]])
  return f'(fun | true=>{P[j,v,1]} | false=>{P[j,v,2]})'
 def claim(i):
  _,l,u,_,_=nodes[i]
  return f'checkTree {m} (fun _=>true) (fun _=>true) {l} {u} {cl(i)}=true'
 leaves=[];branches=[];geo={}
 def cut(i):
  _,_,_,child,size=nodes[i]
  if size<=5:leaves.append(i);return
  for ch in child:cut(ch)
  branches.append(i)
 cut(0);prod={}
 for off in range(0,len(leaves),opt.cover_block):
  name=f'BaseCover{m}Part{off//opt.cover_block:03d}'
  geom=f'BaseGeo{m}Part{off//opt.cover_block:03d}'
  im={'CyclicBaseTree',geom};body='';numeric=''
  for i in leaves[off:off+opt.cover_block]:
   c=cl(i);prod[i]=name;geo[i]=geom
   numeric+=f'def {c} : Cover := {expr(i)}\n'
   body+=f'theorem s{c} : Supported {m-2} {c} := {supported(i,im)}\n'
   numeric+=f'theorem c{c} : {claim(i)} := by decide +kernel\n'
  pr(geom,['CyclicNumericCore'],numeric);pr(name,im,body)
 # Join in topological order, with bounded files and only the imported child dependencies.
 for off in range(0,len(branches),45):
  name=f'BaseCover{m}Join{off//45:03d}'
  geom=f'BaseGeo{m}Join{off//45:03d}'
  im={'CyclicBaseTree',geom};gi=set();body='';numeric=''
  for i in branches[off:off+45]:
   t,_,_,(a,b),_=nodes[i];c=cl(i);im.update([prod[a],prod[b]]);gi.update([geo[a],geo[b]]);prod[i]=name;geo[i]=geom
   numeric+=f'def {c} : Cover := .fork {t[1]} {t[2]} {cl(a)} {cl(b)}\n'
   body+=f'theorem s{c} : Supported {m-2} {c} := ⟨s{cl(a)},s{cl(b)}⟩\n'
   numeric+=f'theorem c{c} : {claim(i)} := Bool.and_eq_true_iff.mpr ⟨c{cl(a)},c{cl(b)}⟩\n'
  im.discard(name);gi.discard(geom);pr(geom,gi,numeric);pr(name,im,body)
 root=cl(0);nm=f'BaseCover{m}Closed'
 body=f'theorem verified_regular_{m} : Cut.CyclicRegularLevel {m} :=\n  level_of_tree (h:={m-2}) (by decide) {root} s{root} c{root}\n#print axioms verified_regular_{m}'
 pr(nm,[prod[0]],body)
 return nm
A,B=[do_base(m,T) for m,T in zip([8,9],data['bases'],strict=True)]
pr('BaseCoverAllRegular',[A,B],'theorem all_regular_staircases : ∀m:ℕ,8≤m→Cut.CyclicRegularLevel m :=\n  Cut.regular_from_eight_nine verified_regular_8 verified_regular_9\n#print axioms all_regular_staircases')
print('Signed predecessor nodes:',len(P),' files:',len(list(out.glob('BaseSigned*.lean'))),'cover files:',len(list(out.glob('BaseCover*.lean'))))
