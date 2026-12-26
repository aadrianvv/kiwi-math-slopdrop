#!/usr/bin/env python3
"""Compute an inexpensive replay plan for JUST the 287 covered Work prefix source tests.
The generated Lean data are suggestions, never axioms. Authenticity is independently proved."""
import re,pathlib,collections,functools,ast,hashlib,json,math,argparse,itertools
P=pathlib.Path
ap=argparse.ArgumentParser();ap.add_argument('formalization',type=P);ap.add_argument('overlay',type=P);ap.add_argument('plan',type=P)
ap.add_argument('--manifest',type=P);ap.add_argument('--emit',action='store_true');a=ap.parse_args()
f=a.formalization/'KiwiLean/S0047';o=a.overlay/'KiwiLean/S0047';pr=json.load(open(a.plan))['files'];git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def pinned(n,kind):
 t=(f if kind=='canonical' else o)/(n+'.lean');b=t.read_bytes();s=pr['KiwiLean/S0047/'+n+'.lean'];assert s['type']==kind and git(b)==s['checksum'],n;return b.decode()
src=(7,6,4,4,2,2,1);rows=[]
for i in range(7):
 for m in re.finditer(r'^def rows(\d+) : List \(List ℕ\) := (\[.*\])$',pinned('FiniteAtlas26Block'+str(i),'canonical'),re.M):
  assert int(m[1])==len(rows);rows.append([tuple(x) for x in ast.literal_eval(m[2])])
assert len(rows)==62 and sum(map(len,rows))==287
Xtable=pinned('FiniteAtlas26Block0','canonical') # pinned Work data are checked below by the original thin-data source plan
datab=(f/'FiniteAtlas26Data.lean').read_bytes();assert git(datab)=='e0ff486662988cbe2529c4065496c762919e5c9e';data=datab.decode();XVals=dict(ast.literal_eval(re.search(r'^def X.*? #(.+?) \(insertionDesc u\)',data,re.M)[1]))
assert len(XVals)==610
code=lambda v:sum(1<<(k-1) for k in itertools.accumulate(v))
xv=lambda c:XVals.get(code(v for v in c if v>1),0)
roots=[(src,c) for R in rows for c in R if xv(c)];assert len(roots)==len(set(roots))==126
def tup(s):return tuple(map(int,s.strip('[]').split(','))) if s!='[]' else ()
base={}
for i in range(2):
 for m in re.finditer(r'⟨(\[[\d,]*\]),(\[[\d,]*\]),(-?\d+),\d+⟩',pinned('Finite26SuffixRows'+str(i),'suffix')):base[tup(m[1]),tup(m[2])]=int(m[3])
assert len(base)==2309
@functools.cache
def geom(u,k):
 r=u+(0,);return [(tuple(i for i in u[:a]+tuple(x-1 for x in u[a+1:b+1])+(d,)+u[b+1:] if i>0),(-1)**(b-a)) for a in range(len(u)) for b in range(a,len(u)) if (d:=r[a]+b-a-k)>=r[b+1] and d<r[b]]
@functools.cache
def v(u,c):
 if not c or c[0]==1:
  return math.factorial(sum(u))//math.prod(u[i]-j+sum(w>j for w in u)-i-1 for i in range(len(u)) for j in range(u[i]))
 return sum(s*v(w,c[1:]) for w,s in geom(u,c[0]))
assert all(v(u,c)==xv(c) for u,c in roots)
seen=set();children={};indeg=collections.Counter()
def go(x):
 indeg[x]+=1
 if x in seen:return
 seen.add(x);u,c=x; ch=[]
 if x not in base and sum(c)>10 and c[0]!=1:ch=[(u_,c[1:]) for u_,sgn in geom(u,c[0])]
 children[x]=ch
 for y in ch:go(y)
for x in roots:go(x)
# Weighted symbolic work: a genuine rim recursion uses a shape-height squared table;
# table hits, small-degree and hook terminals cost a short amount each.
def price(x):
 u,c=x
 if sum(c)<=10:return 5
 if c[0]==1:return 3+sum(u)*len(u)
 return 7+len(u)**2
order=sorted(seen,key=lambda x:(len(x[1]),x))
def score(T):
 cost={}; local={}
 for x in order:
  if x in base:cost[x]=4;continue
  q=price(x)+sum(cost[y] for y in children[x]);local[x]=q;cost[x]=4 if x in T else q
 return sum(local[x] for x in T)+sum(cost[x] for x in roots),max([cost[x] for x in roots]+[local[x] for x in T]),local,cost
choices=[]
for threshold in ([1100] if a.emit else [50,100,180,300,450,700,1100,1600,2400,4000]):
 T=set();co={};local={}
 for x in order:
  if x in base:co[x]=4;continue
  q=price(x)+sum(co[y] for y in children[x]);local[x]=q
  if q>threshold and children[x]:T.add(x);co[x]=4
  else:co[x]=q
 # Avoid caching a root reached only once and a node reached only once and with modest cost.
 # Probe all drops purely combinatorially, preserving the small bounded-step budget.
 for x in list(reversed(order)):
  if x not in T or indeg[x]>1:continue
  potential=T-{x};s,m,*_=score(potential)
  if m<=max(threshold*3,500):T=potential
 s,m,*_=score(T);choices.append((T,s,m));print('threshold',threshold,'seeds',len(T),'symbolic-work',s,'max',m)
if not a.emit:raise SystemExit
assert choices and len(choices)==1 and len(choices[0][0])==186
T,work,maximum=choices[0];N='Finite26RecursiveSource';ns='KiwiLean.S0047.FiniteAtlas26.NativePrefixMemo';dg={};extra_manifest={}
def emit(n, imports, body, alt=None, extra_import=''):
 ns0=ns if alt is None else alt
 s=extra_import+''.join('import KiwiLean.S0047.'+q+'\n' for q in imports)+'\nnamespace '+ns0+'\nnoncomputable section\nset_option maxHeartbeats 0\nset_option maxRecDepth 35000\n\n'+body.strip()+'\n\nend\nend '+ns0+'\n';p=o/(n+'.lean');b=s.encode();dg[n]=git(b)
 if p.exists() and p.read_bytes()!=b:raise RuntimeError('different staging file '+str(p))
 p.write_bytes(b)
def L(x):return '['+','.join(map(str,x))+']'
def rowcode(x):return functools.reduce(lambda g,z:g*128+z,x,1)
def sortkey(x):
 a,b=map(rowcode,x);return b*b+a if a<b else a*a+a+b
def idx(x):return ((code(x[0])*113+code(x[1])*727)%4093)%8
tab=[sorted((x for x in T if idx(x)==i),key=sortkey) for i in range(8)]
assert sum(map(len,tab))==186 and max(map(len,tab))<64
rb=''
for i,Z in enumerate(tab):
 vals=',\n'.join(f'  ⟨{L(u)},{L(c)},{v(u,c)},{sortkey((u,c))}⟩' for u,c in Z)
 rb+=f'def tab{i} : Array NativeChars.MNEntry := #[\n{vals}]\n\n'
rb+='def table : ℕ → Array NativeChars.MNEntry\n'+''.join(f'  | {i} => tab{i}\n' for i in range(8))+'  | _ => #[]\n'
rb+='''
def eligible (c : List ℕ) : Prop := 10 < c.sum ∧ c.head? ≠ some 1
instance (c : List ℕ) : Decidable (eligible c) := by unfold eligible; infer_instance

def prior (u c : List ℕ) : Option ℤ :=
  if eligible c then NativeSuffix.cache u c else none

def bucket (u c : List ℕ) : ℕ :=
  ((NativeChars.tenPartCode u * 113 + NativeChars.tenPartCode c * 727) % 4093) % 8

def extra (u c : List ℕ) : Option ℤ :=
  if eligible c then NativeChars.indexedMN (table (bucket u c)) 8 u c else none

def eval := NativeChars.RecursiveMemo.read prior extra
def good (e : NativeChars.MNEntry) : Bool :=
  decide (NativeChars.EndpointOracle.step eval e.shape e.cycles = e.value)
'''
emit(N+'Oracle',['FiniteRecursiveEndpointOracle','Finite26SuffixOracle'],rb)
# The pilot is one actual local equation from the hard tail. Reused, not verified twice.
_,_,local,cost=score(T); hard=max(T,key=lambda x:(local[x],sortkey(x)));ib=idx(hard);ix=tab[ib].index(hard)
report=f'theorem bounded_pilot : ((tab{ib}.toList.drop {ix}).take 1).all good = true := by decide +kernel\n\n#print axioms bounded_pilot'
emit(N+'Pilot',[N+'Oracle'],report)
# Aggregate in groups of at most three cache states, each equality in the checker, no native_decide.
validated=[];certs=0
for i,Z in enumerate(tab):
 bounds=[0]+[j for j in range(1,len(Z)) if j%3==0]+[len(Z)]
 if i==ib:bounds=sorted(set(bounds+[ix,ix+1]))
 pieces=list(zip(bounds,bounds[1:]));partnames=[];dependencies=[N+'Pilot'] if i==ib else []
 for j in range(0,len(pieces),3):
  names=[];texts=[]
  for k,(b,e) in enumerate(pieces[j:j+3],j):
   name=f'cert_{i}_{k}';names.append(name)
   if i==ib and (b,e)==(ix,ix+1):texts.append(f'theorem {name} : ((tab{i}.toList.drop {b}).take {e-b}).all good = true := bounded_pilot')
   else:texts.append(f'theorem {name} : ((tab{i}.toList.drop {b}).take {e-b}).all good = true := by decide +kernel')
  pn=N+'Checks'+str(i)+'P'+str(j//3);im=[N+'Oracle']
  if i==ib and any((b,e)==(ix,ix+1) for b,e in pieces[j:j+3]):im.append(N+'Pilot')
  emit(pn,im,'\n\n'.join(texts));partnames+=names;dependencies.append(pn);certs+=len(names)
 valbody=f'theorem val{i} : tab{i}.toList.all good = true := by\n'
 valbody+=f'  have h : tab{i}.toList = '+' ++ '.join(f'((tab{i}.toList.drop {b}).take {e-b})' for b,e in pieces)+' := by decide +kernel\n'
 valbody+='  rw [h]\n  simp only [List.all_append,'+','.join(partnames)+',Bool.and_true]'
 vn=N+'Validated'+str(i);emit(vn,dependencies,valbody);validated.append(vn)
proof='''theorem correct_with_prior (hprior : NativeSuffix.fitted = NativeChars.directEndpoint) :
    eval = NativeChars.directEndpoint := by
  apply NativeChars.RecursiveMemo.correct
  · intro u c z h
    by_cases q : eligible c
    · have h' : NativeSuffix.cache u c = some z := by simpa only [prior,if_pos q] using h
      calc
        NativeChars.directEndpoint u c = NativeSuffix.fitted u c :=
          congrFun (congrFun hprior.symm u) c
        _ = z := by simp only [NativeSuffix.fitted,NativeChars.EndpointOracle.read,h',Option.getD_some]
    · simp [prior,q] at h
  · intro u c z h
    by_cases q : eligible c
    · have h' : NativeChars.indexedMN (table (bucket u c)) 8 u c = some z := by
        simpa only [extra,if_pos q] using h
      obtain ⟨e,he,h1,h2,h3⟩ := NativeChars.indexedMN_cited (table (bucket u c)) 8 h'
      have allgood : (table (bucket u c)).toList.all good = true := by
        have hb : bucket u c < 8 := Nat.mod_lt _ (by decide)
        generalize bucket u c = j at hb ⊢
        interval_cases j
'''+''.join(f'        · exact val{i}\n' for i in range(8))+'''      have ok := of_decide_eq_true (List.all_eq_true.mp allgood e (by simpa using he))
      simpa only [h1,h2,h3,eval] using ok
    · simp [extra,q] at h

#print axioms correct_with_prior'''
emit(N+'Correct',validated,proof,extra_import='import Mathlib.Tactic.IntervalCases\n')
# Exact Work order retained; chunk *by actual source load*, without the original 1,643 tree helpers.
rfiles=[];units=[];body='';names=[]
for i,Z in enumerate(rows):
 un=f'prows{i}';hn=f'pcheck{i}';names.append((un,hn))
 unit='def '+un+' : List (List ℕ) := ['+','.join(L(c) for c in Z)+']\n'
 hardlist=[c for c in Z if (src,c) in cost and cost[src,c]>350]; tc=collections.Counter()
 if hardlist and len(Z)>1:
  vals=[]
  for j,c in enumerate(Z):
   hh=f'pa_{i}_{j}';vals.append(hh)
   unit+=f'private theorem {hh} : NativeSuffix.sourceFor eval {L(c)} = true := by decide +kernel\n'
  unit+=f'theorem {hn} : {un}.all (NativeSuffix.sourceFor eval) = true := by\n  simp only ['+un+',List.all_cons,List.all_nil,'+','.join(vals)+',Bool.and_true]\n'
 else:unit+=f'theorem {hn} : {un}.all (NativeSuffix.sourceFor eval) = true := by decide +kernel\n'
 units.append((unit,sum(cost.get((src,c),0) for c in Z)))
batches=[];current=[]
for unit,w in units:
 if current and (sum(k for _,k in current)+w>3600 or len(current)>=5):batches.append(current);current=[]
 current.append((unit,w))
if current:batches.append(current)
for i,G in enumerate(batches):
 n=N+'Reads'+str(i);emit(n,[N+'Oracle','Finite26SuffixInputs'],'\n'.join(s for s,_ in G));rfiles.append(n)
claim='''theorem prefix_all (hprior : NativeSuffix.fitted = NativeChars.directEndpoint) :
    ((NativeWeights.quickPartitionRows 26 26).take 287).all (NativeSuffix.sourceFor NativeChars.directEndpoint) = true := by
  have cover : (NativeWeights.quickPartitionRows 26 26).take 287 = '''+' ++ '.join(x for x,_ in names)+''' := by decide +kernel
  rw [←correct_with_prior hprior,cover]
  simp only [List.all_append,'''+','.join(t for _,t in names)+''',Bool.and_true]

#print axioms prefix_all'''
emit(N+'Complete',[N+'Correct',*rfiles],claim)
# The preceding prefix proof is purely scalar. This separate conversion is the actual irreducible Specht representation.
old=(o/'Finite26SuffixPhysicalSource.lean').read_text()
scope=pr if 'KiwiLean/S0047/Finite26SuffixPhysicalSource.lean' in pr else json.load(open(a.plan.with_name('Finite26SuffixPhysicalSource-source-plan.json')))['files']
assert git(old.encode())==scope['KiwiLean/S0047/Finite26SuffixPhysicalSource.lean']['checksum']
Phead=old[old.index('private theorem src_eq'):old.index('private theorem prefix_cover')];Ptail=old[old.index('theorem table_genuine'):old.index('\nend\nend KiwiLean')]
alc='''private theorem all_src : (quickPartitionRows 26 26).all sourceCheck = true := by
  rw [←List.take_append_drop 287 (quickPartitionRows 26 26),List.all_append,src_eq]
  exact Bool.and_eq_true.mpr ⟨prefix_all NativeSuffix.fitted_eq,NativeSuffix.all_src⟩
'''
emit(N+'Physical',[N+'Complete','Finite26SuffixAllSource','Finite26DirectAgrees','FiniteOracle26WeightsComplete','FiniteAtlas26Data'],'open OAI.Saxl OAI.Saxl.Columns YoungDiagram Finset FiniteCore\n\n'+Phead+alc+'\n'+Ptail)
early=(o/'Finite26SuffixPhysicalFirst128.lean').read_text()
scope=pr if 'KiwiLean/S0047/Finite26SuffixPhysicalFirst128.lean' in pr else json.load(open(a.plan.with_name('Finite26SuffixPhysicalFirst128-source-plan.json')))['files']
assert git(early.encode())==scope['KiwiLean/S0047/Finite26SuffixPhysicalFirst128.lean']['checksum']
body=early[early.index('open OAI'):early.index('\nend\nend KiwiLean')]
emit(N+'First128',[N+'Physical'],body)
assert a.manifest
a.manifest.write_text(json.dumps({'format':1,'canonical_pin':'901802aa44bd2666f1bb168f94a367f88b36299f','source_blobs':dg,'substitution':{'prefix_rows':287,'nonzero_source_reads':126,'additional_cited_dag_states':len(T),'prior_suffix_states':2309,'original_physical_source_tree_modules_needed':0,'catalogue_groups':len(rows),'groups_of_reads':len(rfiles),'local_certificates':certs,'pilot_bucket_index':[ib,ix],'maximum_symbolic_step':maximum,'total_symbolic_work':work},'status':'source plan only until native replay','physical_endpoint':ns+'.actual_character'},indent=2,sort_keys=True)+'\n')
print('Source-prefix build:',len(dg),'modules;',len(tab),'buckets;',len(rfiles),'read files; pilot',ib,ix,local[hard], flush=True)
