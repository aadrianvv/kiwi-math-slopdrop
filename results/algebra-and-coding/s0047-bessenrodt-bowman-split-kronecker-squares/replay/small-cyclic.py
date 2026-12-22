
import itertools, functools, math
@functools.cache
def parts(n,k):
 if n==0:return ((),)
 return tuple((j,)+r for j in range(min(n,k),0,-1) for r in parts(n-j,j))
@functools.cache
def ch(a,p):
 if not p:return 1
 v=0
 for b in parts(sum(a)-p[0],sum(a)-p[0]):
  if len(b)>len(a) or any(t>a[i] for i,t in enumerate(b)):continue
  rows=[]
  for i,t in enumerate(a):
   s=b[i] if i<len(b) else 0
   if s<t:rows.append((i,s+1,t))
  if any(v!=u+1 or min(i,j)!=max(k,l) for (u,k,i),(v,l,j) in zip(rows,rows[1:])):continue
  v+=(-1)**(len(rows)-1)*ch(b,p[1:])
 return v
def perm_sign(p):
 return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def polytabloid(shape,reflection):
 n=sum(shape)
 cells=[(i,j) for i,length in enumerate(shape) for j in range(length)]
 loc={s:i for i,s in enumerate(cells)}
 cols=[[loc[(i,shape[i]-1-j if reflection else j)] for i,b in enumerate(shape) if j<b] for j in range(shape[0])]
 col_perm=[list((p,perm_sign(p)) for p in itertools.permutations(range(len(c)))) for c in cols]
 d={}
 for v in itertools.product(*col_perm):
  a=[None]*n
  for c,(p,s) in zip(cols,v):
   for j,l in enumerate(p):
    a[c[l]]=j
  a=tuple(a)
  assert a not in d
  d[a]=math.prod(s for _,s in v)
 return d
def ct(sig):
 n=len(sig); used=set();l=[]
 for i in range(n):
  if i not in used:
   j,t=i,0
   while j not in used:
    used.add(j); t+=1; j=sig[j]
   l.append(t)
 return tuple(sorted(l,reverse=True))
def inner(Q,sig,R):
 return sum(s*Q.get(tuple(word[j] for j in sig),0) for word,s in R.items())
def calc(shape):
 n=sum(shape);p=polytabloid(shape,0);q=polytabloid(shape,1)
 kp={};kf={}
 for g in itertools.permutations(range(n)):
  a=ct(g)
  kp[a]=kp.get(a,0)+inner(p,g,p)*inner(q,g,q)
  kf[a]=kf.get(a,0)+inner(p,g,q)*inner(q,g,p)
 for l in parts(n,n):
  O=sum(ch(l,a)*w for a,w in kp.items());F=sum(ch(l,a)*w for a,w in kf.items())
  print(l,O+F,O-F)
calc((3,2,1))

