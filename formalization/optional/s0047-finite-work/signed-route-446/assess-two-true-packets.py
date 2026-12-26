"""Enumerate genuine two-packet S15->S27 transfers; exact integer character constraints, no CAS.
Returns candidate factorizations; this is a search tool, not a Lean theorem."""
import ast,collections,functools,itertools,math,re,argparse,json
from pathlib import Path
C=collections.Counter;cache=functools.cache
@cache
def parts(n,k):
 return ((),) if n==0 else tuple((i,)+u for i in range(1,min(n,k)+1) for u in parts(n-i,i))
@cache
def tr(a):return tuple(sum(y>x for y in a) for x in range(max(a,default=0)))
def st(c):return tuple(sorted(c.elements(),reverse=True))
@cache
def ctab(u,cs):
 if not cs:return int(not u)
 k=cs[0];b=[v+len(u)-1-i for i,v in enumerate(u)];s=0
 for i,x in enumerate(b):
  y=x-k
  if y<0 or y in b:continue
  t=sorted(b[:i]+b[i+1:]+[y],reverse=True);v=tuple(z-len(t)+j+1 for j,z in enumerate(t) if z-len(t)+j+1>0)
  s+=(-1)**sum(y<z<x for z in b)*ctab(v,cs[1:])
 return s
@cache
def z(t):
 return math.prod(k**v*math.factorial(v) for k,v in C(t).items())
@cache
def sq(t):
 return tuple(sorted(sum(((j,) if j%2 else (j//2,j//2) for j in t),()),reverse=True))
@cache
def true_splits(u,v):
 n=sum(u);N=math.factorial(n);assert sum(v)==n;a=b=0
 for r in parts(n,n):
  m=N//z(r);c=ctab(v,r);x=ctab(u,r);a+=m*x*x*c;b+=m*ctab(u,sq(r))*c
 assert (a+b)%(2*N)==(a-b)%(2*N)==0
 return (a+b)//(2*N),(a-b)//(2*N)
@cache
def eligible(u):
 return tuple((v,true_splits(u,tr(v))) for v in parts(sum(u),sum(u)) if any(true_splits(u,tr(v))))
def before_after(L,D):
 ls=C(L);ds=C(D)
 for vals in itertools.product(*(range(v+1) for v in ls.values())):
  u=C(dict(zip(ls,vals)));v=tr(st(u));vv=C(v)
  if ds<=vv:
   yield st(vv-ds),st(ls-u)
@cache
def prof(w):return tr(w)
def fits(row,w):
 u=prof(w);m=tuple((row[i] if i<len(row) else 0)-(u[i] if i<len(u) else 0) for i in range(max(len(row),len(u))+1))
 return all(m[i]>=m[i+1] for i in range(len(m)-1)) and m[0]>=2 and (m[2]>0 or m[1]>=3)
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--worktree',required=True,type=Path);args=ap.parse_args();d=args.worktree/'KiwiLean/S0047';L=(8,6,4,3,2,2,1,1);D=(5,4,3,2,1)
 rs={};decomps=list(before_after(L,D))
 for a,b in decomps:
  for (v,c),(w,e) in itertools.product(eligible(a),eligible(b)):
   r=tuple(sorted(v+w,reverse=True));evidence=(a,b,v,w,c,e)
   if r not in rs or max(sum(a),sum(b))<max(map(sum,rs[r][:2])):rs[r]=evidence
 q=''.join((d/f'Middle27SlimBlock{i}.lean').read_text() for i in [2,6]);ct=C();hitt={};rec=[]
 for n,x,y in re.findall(r'(?m)^theorem band_ok(\d+) : checked (\d+) (\d+) band\1 = true',q):
  x,y=int(x),int(y);rr=[(x,y)+l for l in parts(27-x-y,y) if len(l)>=5]
  hints=ast.literal_eval(re.search(rf'(?ms)^def band{n} : List Hint := (\[.*?\])\s*\ntheorem band_',q)[1]);assert len(rr)==len(hints)
  for i,(tag,j,_) in enumerate(hints):
   mu=rr[i];hits=[w for w in rs if fits(mu,w)]
   if hits:ct[tag]+=1
   target=len(rec)
   for w in hits:hitt.setdefault(w,set()).add(target)
   rec.append((tag,mu))
 print('genuine two-packet path:',len(rs),'of 77 degree-12 profiles; tall tags covered',dict(ct))
 print('tag1 not reached',[mu for k,(tag,mu) in enumerate(rec) if tag==1 and not any(k in s for s in hitt.values())])
 target={k for k,(tag,_) in enumerate(rec) if tag==1 and any(k in s for s in hitt.values())};todo=set(target);sel=[]
 while todo:
  w=max(hitt,key=lambda w:len(hitt[w]&todo));num=len(hitt[w]&todo);todo-=hitt[w];sel.append((w,num))
 print('routed targets cover using',len(sel),'two-packet choices:',sel)
 data={'source':L,'donor':D,'allReachableProfiles':[[w,e] for w,e in sorted(rs.items())],'testedRowCount':len(rec),'winsByOriginalTag':dict(ct),'routedSubsetGreedyCover':sel}
 (args.worktree/'s15-two-true-packets.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
if __name__=='__main__':main()
