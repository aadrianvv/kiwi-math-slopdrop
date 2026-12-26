#!/usr/bin/env python3
"""Verify long true signed prefixes one short scalar-vector reading at a time.
Every class is retained, in its given order; the five integer moments add."""
from gen26 import *
from gen26targets import pre,end
import os,shutil
qpre='\nnamespace KiwiLean.S0047.FiniteAtlas26.NativeTargets.Sliced\nnoncomputable section\nset_option maxHeartbeats 0\nset_option maxRecDepth 35000\n'
qend='\nend\nend KiwiLean.S0047.FiniteAtlas26.NativeTargets.Sliced\n'
def imports(xs):return ''.join('import KiwiLean.S0047.'+q+'\n' for q in xs)
def put(name,s):
 f=out/(name+'.lean');t=f.with_suffix('.partial');t.write_text(s);t.replace(f)
def moment(chunk):
 return tuple(sum(w*a*y if t==0 else w*b*y if t==1 else w*a*a if t==2 else w*b*b if t==3 else w*y*y for (c,w,a,b),y in chunk) for t in range(5))
def tup(m):return '('+','.join(map(str,m))+')'
def getk(v):return 0 if exempt(v) else lim[code(v)]
def go():
 hardmodules={};hardcount=parts=0
 for ix,v in enumerate(P):
  k=getk(v)
  if k<8:continue
  hardcount+=1
  u=trans(v) if len(v)>v[0] else v
  vals=[(e,val(u,e[0])*((-1)**(26+len(e[0])) if u!=v else 1)) for e in order[:k]]
  assert len(vals)==k
  chunks=[(j,vals[j:j+6]) for j in range(0,k,6)]
  packs=[];allnames=[];data=[];sL=L(v)
  for start in range(0,len(chunks),6):
   group=chunks[start:start+6];q=f'Finite26Trace{ix}Part{start//6}';packs.append(q)
   s=imports(['Finite26PrefixMoments'])+qpre
   for j,vs in group:
    J=len(vs);y=[d for e,d in vs];t=moment(vs);sl=f'((entries.drop {j}).take {J})';dj=f'moment_{ix}_{j}'
    s+=f'private theorem read_{ix}_{j} : {sl}.map (fun e => e.value NativeChars.fitted {sL}) = ({L(y)} : List ℤ) := by decide +kernel\n'
    s+=f'theorem {dj} : tally NativeChars.fitted {sL} {sl} = {tup(t)} := by\n  rw [tally_values,read_{ix}_{j}]\n  decide +kernel\n'
    data.append((sl,t));allnames.append(dj);parts+=1
   put(q,s+qend)
  name=f'Finite26Shape{ix}';hardmodules[ix]=name
  s=imports(packs)+qpre
  m=moment(vals);s+=f'theorem shape_{ix} : targetCheck {sL} = true := by\n  apply target_of_moments _ {tup(m)}\n  · have cut : entries.take (limit {sL}) = '+' ++ '.join(sl for sl,t in data)+' := by rfl\n    rw [cut]\n'
  if len(data)==1:s+=f'    exact {allnames[0]}\n'
  else:
   total='('+tup(data[0][1])+' : Moments)'
   for sl,t in data[1:]:total=f'({total} + ({tup(t)} : Moments))'
   s+='    simpa only [tally_append,'+','.join(allnames)+f'] using (show {total} = {tup(m)} from by decide +kernel)\n'
  s+='  · decide +kernel\n  · decide +kernel\n'
  put(name,s+qend)
 allrows=[P[j:j+8] for j in range(0,len(P),8)]
 for q in range(31):
  rowids=list(range(q*10,min(q*10+10,len(allrows))));leaves=[]
  for t0 in range(0,len(rowids),2):
   ids=rowids[t0:t0+2];used=[hardmodules[i] for j in ids for i in range(8*j,min(8*j+8,len(P))) if i in hardmodules]
   name=f'Finite26Input{q}Pair{t0//2}';leaves.append(name)
   s=pre(['FiniteOracle26NativeInputs',f'FiniteOracle26WeightBatch{q}',*used])
   for j in ids:
    vs=allrows[j];s+=f'theorem src{j} : NativeWeights.rows{j}.all sourceCheck = true := by decide +kernel\n'
    names=[]
    for d,v in enumerate(vs):
     i=8*j+d
     if i in hardmodules:names.append(f'Sliced.shape_{i}')
     else:
      dj=f'small_{i}';names.append(dj)
      s+=f'private theorem {dj} : targetCheck {L(v)} = true := by decide +kernel\n'
    s+=f'theorem tr{j} : NativeWeights.rows{j}.all targetCheck = true := by\n  simp only [NativeWeights.rows{j},List.all_cons,List.all_nil,'+','.join(names)+',Bool.and_true]\n'
   put(name,s+end)
  put(f'FiniteOracle26InputBatch{q}',imports(leaves)+'\n/-! Bounded input slices. -/\n')
 print('Split',hardcount,'long shapes;',parts,'six-class integer-vector reads.',flush=True)
if __name__=='__main__':go()
