"""Min-cost BOTH-signed semigroup witness DAG for actual shape rows, with exact finite-character leaf values.
True ordinary and twisted class sums certify the POSITIVE chosen sector for each leaf. No Lean execution here."""
from pathlib import Path
import runpy,argparse,collections,itertools,functools,ast,re,json,time
M=runpy.run_path(str(Path(__file__).with_name('assess-two-true-packets.py')))
parts,tr,eligible,st,C,cache,true_splits=(M[k] for k in ('parts','tr','eligible','st','C','cache','true_splits'))
ap=argparse.ArgumentParser();ap.add_argument('--worktree',required=True,type=Path);ap.add_argument('--cap',type=int,default=15);ap.add_argument('--prior',action='store_true');ap.add_argument('--formalization',required=True,type=Path);a=ap.parse_args();d=a.worktree/'KiwiLean/S0047';L=(8,6,4,3,2,2,1,1);t0=time.monotonic();INF=10**100
def canon(u):return min(u,tr(u))
@cache
def enc(v):return sum(1<<(5*(i-1)) for i in v)
@cache
def dec(k):
 v=[];i=1
 while k:v.extend([i]*(k%32));k//=32;i+=1
 return tuple(reversed(v))
@cache
def spl(u):
 out={}
 for turn,t in enumerate((u,tr(u))):
  cc=C(t)
  for vals in itertools.product(*(range(v+1) for v in cc.values())):
   g=C(dict(zip(cc,vals)));v,w=st(g),st(cc-g)
   if not v or not w:continue
   vv,ww=canon(v),canon(w)
   if vv>ww:v,w=w,v;vv,ww=ww,vv
   out.setdefault((vv,ww),(v,w,turn))
 return sorted(out.items(),key=lambda z:(max(map(sum,z[0])),z[0]))
# Explicit zero-cost optional prior only on already verified prescribed source n=10..14,
# title not needed by default; require exact finite nonexceptional condition.
s0=(a.formalization/'KiwiLean/S0047/FiniteSources.lean').read_text();pats=ast.literal_eval(re.search(r'def sourceTable : List \(List ℕ\) :=\s*(\[[\s\S]*?\])\n\n',s0)[1]);priors={canon(tuple(pats[j])):10+j for j in range(5)}
def req(r):return len(r)>1 and r[0]>1 and not(len(r)==2 and r[1]<=2)
@cache
def solve(u):
 n=sum(u);R={};nodes={}
 if n<=a.cap:
  for v,c in eligible(u):
   k=enc(v);canprior=a.prior and u in priors and req(tr(v));tag='prior' if canprior else 'direct'
   cost=2 if canprior else (4**n)*10
   b=[INF,INF]
   for i,z in enumerate(c):
    if z>0:b[i]=cost;nodes[(k,i)]=(tag,)
   R[k]=b
 for (v,w),proof in spl(u):
  A=solve(v)[0];B=solve(w)[0]
  for x,A0 in A.items():
   a0,a1=A0
   for y,B0 in B.items():
    b0,b1=B0;k=x+y;prev=R.get(k)
    if prev is None:prev=[INF,INF];R[k]=prev
    c0=a0+b0+7;c1=a1+b1+7
    if c1<c0:c0=c1;i=1
    else:i=0
    if c0<prev[0]:prev[0]=c0;nodes[k,0]=('step',v,x,i,w,y,i,proof)
    c0=a0+b1+7;c1=a1+b0+7
    if c1<c0:c0=c1;i=1
    else:i=0
    if c0<prev[1]:prev[1]=c0;nodes[k,1]=('step',v,x,i,w,y,1-i,proof)
 return R,nodes
q=''.join((d/f'Middle27SlimBlock{i}.lean').read_text() for i in [2,6]);rec=[]
for n,x,y in re.findall(r'(?m)^theorem band_ok(\d+) : checked (\d+) (\d+) band\1 = true',q):
 x,y=int(x),int(y);rr=[(x,y)+l for l in parts(27-x-y,y) if len(l)>=5];h=ast.literal_eval(re.search(rf'(?ms)^def band{n} : List Hint := (\[.*?\])\s*\ntheorem band_',q)[1]);assert len(rr)==len(h);rec.extend((u,z[0],n,i) for i,(u,z) in enumerate(zip(rr,h)))
u=canon(L);R,N=solve(u);want=[(row,n,i) for row,z,n,i in rec if z==1];D={};refs={}
def use(u,k,i):
 key=(u,k,i)
 if key in refs:return refs[key]
 z=solve(u)[1][k,i];kind=z[0];o={'source':u,'columns':dec(k),'symmetric':i==0,'kind':kind}
 if kind=='step':
  _,v,x,ip,w,y,jp,(v0,w0,t)=z
  o.update({'left':use(v,x,ip),'right':use(w,y,jp),'actualLeftSource':v0,'actualRightSource':w0,'conjugateResult':bool(t)})
 elif kind=='direct':o['trueMultiplicities']=true_splits(u,tr(dec(k)))
 else:o['priorDegree']=priors[u]
 o['id']=len(D);D[len(D)]=o;refs[key]=o['id'];return o['id']
ordered=[];costProfile=C()
for row,band,j in want:
 k=enc(tr(row));p,m=R.get(k,[INF,INF]);assert p<INF and m<INF,(row,p,m)
 dst=[use(u,k,i) for i in (0,1)];ordered.append({'originalBand':band,'originalOffset':j,'targetRow':row,'positiveNode':dst[0],'negativeNode':dst[1]})
D=list(D.values());leafs=[z for z in D if z['kind']=='direct'];sizes=C(sum(z['source']) for z in leafs);print('time',round(time.monotonic()-t0,2),'nodes',len(D),'join',sum(z['kind']=='step' for z in D),'prior',sum(z['kind']=='prior' for z in D),'leafs',len(leafs),dict(sorted(sizes.items())),'worst',max(sizes),flush=True)
r={'degree':27,'targetCount':len(ordered),'proof':'each step is signed vertical source addition with genuine optional transposes and horizontal target addition (Boolean equality of signs). Each direct leaf has integer signed class sums.','cap':a.cap,'assumeNativePrior10to14':a.prior,'leafSizeDistribution':dict(sizes),'nodes':D,'targets':ordered}
(a.worktree/('optimized-446-routes-'+('with-low-donors' if a.prior else 'independent')+'.json')).write_text(json.dumps(r,separators=(',',':'),sort_keys=True)+'\n')
