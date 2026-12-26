#!/usr/bin/env python3
"""Selective two-tier square-fibre certificates (exact integer arithmetic, NOT Lean).
Usage: python pinned-square-certificate.py formalization previous-docket.json result.json
The docket's summary.n and unresolved shapes normally come from sparse-source-envelope.py.
For a true individual verification, rerun with --replay result.json: this evaluates ONLY
the union of the prescribed original source/target character reads for each winning certificate.
"""
from functools import cache
from pathlib import Path
from collections import Counter,defaultdict
import argparse,math,json,re,hashlib
P=argparse.ArgumentParser(description=__doc__);P.add_argument('formalization',type=Path);P.add_argument('docket',type=Path);P.add_argument('output',type=Path);P.add_argument('--replay',type=Path);P.add_argument('--limit',type=int);A=P.parse_args()
docket=json.loads(A.docket.read_text());n=int(docket['summary']['n']);N=math.factorial(n);wanted=[tuple(y) for y in docket['unresolved']];wanted=wanted[:A.limit] if A.limit else wanted
def hashit(b):return hashlib.sha256(b).hexdigest()
@cache
def parts(n,k):
 if n==0:return ((),)
 if not k:return ()
 if k>n:return parts(n,n)
 return parts(n,k-1)+tuple((k,)+r for r in parts(n-k,k))
@cache
def transpose(l):return tuple(sum(1 for v in l if v>i) for i in range(l[0] if l else 0))
@cache
def dim(l):
 t=transpose(l);return math.factorial(sum(l))//math.prod(l[i]-j+t[j]-i-1 for i in range(len(l)) for j in range(l[i]))
@cache
def strip(l,k):
 b=tuple(v+len(l)-i-1 for i,v in enumerate(l));out=[]
 for i,c in enumerate(b):
  d=c-k
  if d<0 or d in b:continue
  bb=sorted(b[:i]+b[i+1:]+(d,),reverse=True)
  nu=tuple(z for j,t in enumerate(bb) if (z:=t-len(l)+j+1)>0)
  out.append((nu,(-1)**sum(d<z<c for z in b)))
 return out
@cache
def char(l,r):
 if not r:return int(not l)
 if r[0]==1:return dim(l)
 return sum(sign*char(a,r[1:]) for a,sign in strip(l,r[0]))
def square(r):return tuple(sorted((j//2 if j%2==0 else j for j in r for _ in range(2 if j%2==0 else 1)),reverse=True))
r=parts(n,n);ix={v:i for i,v in enumerate(r)}
den=[math.prod(j**a*math.factorial(a) for j,a in Counter(rr).items()) for rr in r]
w=[N//c for c in den];assert all(w[i]*den[i]==N for i in range(len(r)))
z=[math.isqrt(c) for c in den];qi=[ix[square(rr)] for rr in r];fib=defaultdict(list)
for i,q in enumerate(qi):fib[q].append(i)
alpha={q:sum(w[i] for i in ii) for q,ii in fib.items()}
assert all(v%w[q]==0 for q,v in alpha.items())
rs=sorted(fib,key=lambda q:-(alpha[q]//w[q]));rho=[alpha[q]//w[q] for q in rs]+[0]
even=sorted([i for i in range(len(r)) if (n-len(r[i]))%2==0],key=lambda i:-z[i])
data=(A.formalization/'KiwiLean/S0047/FiniteSources.lean').read_text().split('def sourceTable')[1].split('def finiteSourceRows')[0]
source=[tuple(map(int,re.findall(r'\d+',v))) for v in re.findall(r'\[([0-9,]+)\]',data)][n-10]
assert sum(source)==n and transpose(source)==source
@cache
def x(i):return char(source,r[i])
@cache
def ordinary(j):
 assert 1<=j<=len(even);js=even[:j];nz=[i for i in js if x(i)];ener=sum(w[i]*x(i)**2 for i in nz);assert ener<=N
 return nz,(z[even[j]] if j<len(even) else 0)*(N-ener)
@cache
def twist(h):
 assert 1<=h<=len(rs);Q=rs[:h];e=sum(w[q]*x(q)**2 for q in Q);u=sum(alpha[q]*x(q)**2 for q in Q)+rho[h]*(N-e)
 assert e<=N
 I=sorted((w[i]*x(q)**2,i) for q in Q if x(q) for i in fib[q]);I.reverse()
 return u,I
def oracle(v):
 vv=min(v,transpose(v),key=lambda l:(len(l),l));dual=vv!=v
 @cache
 def y(i):return char(vv,r[i])*(-1 if dual and (n-len(r[i]))%2 else 1)
 return y
def receipt(v,j,h,k,y):
 I,bud=ordinary(j);U,J=twist(h);assert 0<=k<=len(J)
 I=set(I);J=J[:k]
 O=sum(w[i]*x(i)**2*y(i) for i in I)-bud
 T=sum(w[i]*x(qi[i])*y(i) for _,i in J)
 uy=N-sum(w[i]*y(i)**2 for _,i in J);ux=U-sum(a for a,_ in J)
 assert ux>=0 and uy>=0
 slack=O-abs(T);gap=slack**2-ux*uy
 ans=(slack>0 and gap>0)
 return ans,{'source':len(set(rs[:h])|set(even[:j])),'target':len(I|{i for _,i in J}),'j':j,'h':h,'k':k,'ordinary_lower':str(O),'paid_twist':str(T),'unpaid_source_upper':str(ux),'unpaid_target_energy':str(uy),'gap':str(gap)}
if A.replay:
 expected=json.loads(A.replay.read_text());assert expected['n']==n and expected['source']==list(source)
 records=expected['passed'];assert set(map(tuple,wanted))=={tuple(t['shape']) for t in records}|set(map(tuple,expected['unresolved']))
 for t in records:
  v=tuple(t['shape']);b=t['bill'];ok,rep=receipt(v,b['j'],b['h'],b['k'],oracle(v));assert ok and b==rep
  char.cache_clear();strip.cache_clear();dim.cache_clear()
 A.output.write_text(json.dumps({'n':n,'passed':len(records),'replay_input_sha256':hashit(A.replay.read_bytes()),'all_bills_exact':True},sort_keys=True,indent=2)+'\n');print(n,len(records),'selected bills checked',flush=True);raise SystemExit
jsteps=sorted({min(j,len(even)) for j in (5,10,20,50,100,200,500,1000,2000,4000,8000,len(even))})
hsteps=sorted({min(h,len(rs)) for h in (12,40,120,400,1200,4000)})
ksteps=(1,3,6,12,25,50,100,200,400,800,1600,3200,6400)
win=[];lose=[]
for e,v in enumerate(wanted):
 y=oracle(v);Os=[];acc=last=0
 for j in jsteps:
  ii,budget=ordinary(j)
  for i in ii[last:]:acc+=w[i]*x(i)**2*y(i)
  last=len(ii);Os.append((j,ii,acc-budget))
 best=None
 for h in hsteps:
  U,I=twist(h);k0=T=E1=E2=0
  for k in sorted({min(k,len(I)) for k in ksteps}):
   for charge,i in I[k0:k]:
    value=y(i);T+=w[i]*x(qi[i])*value;E1+=charge;E2+=w[i]*value**2
   k0=k
   assert E1<=U and E2<=N
   B=abs(T)+math.isqrt((U-E1)*(N-E2))
   for j,oo,O in Os:
    if O>B:
     tr=len(set(oo)|{i for _,i in I[:k]});sr=len(set(rs[:h])|set(even[:j]));cand=(sr+tr,tr,sr,j,h,k)
     if best is None or cand<best:best=cand
     break
 if best is None:lose.append(v)
 else:
  j,h,k=best[3:];ok,b=receipt(v,j,h,k,y);assert ok
  win.append({'shape':list(v),'bill':b})
 if e%6==0:y.cache_clear();char.cache_clear();strip.cache_clear();dim.cache_clear()
 if e%100==99:print(n,e+1,len(win),'passed',flush=True)
d={'n':n,'source':source,'initial':len(wanted),'passed':win,'unresolved':lose,'docket_sha256':hashit(A.docket.read_bytes()),'note':'Each passed row is a sufficient exact-integer certificate, not a native degree result. Source/target read counts refer to verifying its chosen bill, not the exploratory search.'}
A.output.write_text(json.dumps(d,sort_keys=True,separators=(',',':'))+'\n')
print(n,len(win),'/',len(wanted),'sha',hashit(A.output.read_bytes()),flush=True)
