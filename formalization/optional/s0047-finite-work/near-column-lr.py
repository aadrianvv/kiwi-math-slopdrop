#!/usr/bin/env python3
"""Compute ordinary and signed split coefficients near the sign column using only S_m (m≤k)
and a downward branching neighborhood of the prescribed source. No S_n character table."""
from functools import cache
from collections import defaultdict, Counter
from math import factorial,prod
from pathlib import Path
import sys,re,json
@cache
def parts(n,k):
 if n==0:return ((),)
 if not k:return ()
 if k>n:return parts(n,n)
 return parts(n,k-1)+tuple((k,)+r for r in parts(n-k,k))
@cache
def tr(l):return tuple(sum(1 for v in l if v>i) for i in range(l[0] if l else 0))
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
 return sum(sign*char(a,r[1:]) for a,sign in strip(l,r[0]))
@cache
def weight(r):return factorial(sum(r))//prod(i**k*factorial(k) for i,k in Counter(r).items())
def square(r):return tuple(sorted((j//2 if j%2==0 else j for j in r for _ in range(2 if j%2==0 else 1)),reverse=True))
@cache
def skew_inventory(source,cyc):
 if not cyc:return {source:1}
 old=skew_inventory(source,cyc[1:]);m=defaultdict(int)
 for l,w in old.items():
  for a,s in strip(l,cyc[0]):m[a]+=w*s
 return {a:s for a,s in m.items() if s}
@cache
def lr(source,m):
 ca=parts(m,m);beta=skew_inventory(source,(1,)*m);D={}
 for l in beta:
  row={}
  for d in ca:
   c=sum(weight(v)*char(d,v)*skew_inventory(source,v).get(l,0) for v in ca)
   assert c%factorial(m)==0 and c>=0
   if c:row[d]=c//factorial(m)
  if row:D[l]=row
 return D
@cache
def kr(x,y,t):
 m=sum(t);s=sum(weight(r)*char(x,r)*char(y,r)*char(t,r) for r in parts(m,m));assert s%factorial(m)==0;return s//factorial(m)
@cache
def adams(x,t):
 m=sum(t);s=sum(weight(r)*char(x,square(r))*char(t,r) for r in parts(m,m));assert s%factorial(m)==0;return s//factorial(m)
@cache
def induced(source,t):
 D=lr(source,sum(t));o=u=g=0
 for b,row in D.items():
  dual=D.get(tr(b),{})
  for x,c in row.items():
   o+=sum(c*d*kr(x,y,t) for y,d in dual.items())
   if b==tr(b):
    h=(sum(b)-sum(v>i for i,v in enumerate(b)))//2
    u+=(-1)**h*c*adams(x,t)
    g+=c*abs(adams(x,t))
 return o,u,g
def vstrip(l,t):
 return len(t)<=len(l) and all(0<=a-(t[i] if i<len(t) else 0)<=1 for i,a in enumerate(l))
def solve(source,mu):
 n=sum(source);assert sum(mu)==n
 l=tr(mu);tail=l[1:];k=sum(tail);o=t=b=0
 for m in range(k+1):
  for v in parts(m,m):
   if vstrip(tail,v):
    a,e,f=induced(source,tr(v));o+=(-1)**(k-m)*a;t+=(-1)**(k-m)*e;b+=f
 assert (o+t)%2==0 and o>=abs(t) and abs(t)<=b
 return (o+t)//2,(o-t)//2,o,b
if __name__=='__main__':
 n=int(sys.argv[1]);lim=int(sys.argv[2]);root=Path(sys.argv[3])
 data=(root/'KiwiLean/S0047/FiniteSources.lean').read_text().split('def sourceTable')[1].split('def finiteSourceRows')[0]
 source=[tuple(map(int,re.findall(r'\d+',v))) for v in re.findall(r'\[([0-9,]+)\]',data)][n-10]
 obj=[]
 for k in range(lim+1):
  for tail in parts(k,k):
   if tail and tail[0]>n-k:continue
   v=tr((n-k,)+tail);p,m,o,b=solve(source,v);obj.append({'target_rows':v,'boxes_off_first_column':k,'symmetric':p,'alternating':m,'ordinary':o,'unsigned_twist_upper':b})
 if len(sys.argv)>4:Path(sys.argv[4]).write_text(json.dumps({'source':source,'n':n,'layers':obj},sort_keys=True,indent=2)+'\n')
 print('n',n,'layers',len(obj),'ordinary greater than sign-free upper by depth',{k:sum(r['ordinary']>r['unsigned_twist_upper'] for r in obj if r['boxes_off_first_column']==k) for k in range(lim+1)},'LR sizes',{m:len(lr(source,m)) for m in range(lim+1)},flush=True)
