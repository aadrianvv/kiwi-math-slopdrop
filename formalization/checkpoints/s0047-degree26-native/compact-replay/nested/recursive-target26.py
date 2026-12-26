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
rootvalue={}
group=[]
for i in range(7):
 for m in re.finditer(r'^private theorem ready(\d+) : reuseEndpoint (\[.*?\]) = directEndpoint := by',pinned('FiniteAtlas26Block'+str(i),'canonical'),re.M):
  ez=ast.literal_eval(m[2]); group.append([(tuple(u),tuple(c)) for (u,c),z in ez])
  for (u,c),z in ez:
   k=tuple(u),tuple(c)
   assert k not in rootvalue
   rootvalue[k]=z
roots=list(rootvalue)
assert len(group)==18 and len(roots)==119,(len(group),len(roots))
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
assert all(v(u,c)==rootvalue[u,c] for u,c in roots)
for m in re.finditer(r'⟨(\[[\d,]*\]),(\[[\d,]*\]),(-?\d+),\d+⟩',(o/'Finite26RecursiveSourceOracle.lean').read_text()):
 k=tup(m[1]),tup(m[2]);assert k not in base;base[k]=int(m[3])
assert len(base)==2495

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
assert choices and len(choices)==1 and len(choices[0][0])==197
T,work,maximum=choices[0]
# Each high-cost retained Work target endpoint itself is cached: the final
# per-shape cuts perform only top-level lookups, as in Work's certificates.
original_seeds=len(T);T=T.union(r for r in roots if r not in base)
assert all(sum(c)>10 and c[0]!=1 for u,c in T)
assert git((o/'Finite26RecursiveSourceOracle.lean').read_bytes())=='af966cd945843c7fb65e40e4b3499fd1ff1f8709'
N='Finite26RecursiveTarget';ns='KiwiLean.S0047.FiniteAtlas26.NativeTargetMemo';dg={};extra_manifest={}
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
assert sum(map(len,tab))==len(T) and max(map(len,tab))<100
rb=''
for i,Z in enumerate(tab):
 vals=',\n'.join(f'  ⟨{L(u)},{L(c)},{v(u,c)},{sortkey((u,c))}⟩' for u,c in Z)
 rb+=f'def tab{i} : Array NativeChars.MNEntry := #[\n{vals}]\n\n'
rb+='def table : ℕ → Array NativeChars.MNEntry\n'+''.join(f'  | {i} => tab{i}\n' for i in range(8))+'  | _ => #[]\n'
rb+='''
def eligible (c : List ℕ) : Prop := 10 < c.sum ∧ c.head? ≠ some 1
instance (c : List ℕ) : Decidable (eligible c) := by unfold eligible; infer_instance

def prior (u c : List ℕ) : Option ℤ :=
  match NativePrefixMemo.prior u c with
  | some z => some z
  | none => NativePrefixMemo.extra u c

def bucket (u c : List ℕ) : ℕ :=
  ((NativeChars.tenPartCode u * 113 + NativeChars.tenPartCode c * 727) % 4093) % 8

def extra (u c : List ℕ) : Option ℤ :=
  if eligible c then NativeChars.indexedMN (table (bucket u c)) 8 u c else none

def eval := NativeChars.RecursiveMemo.read prior extra

/-- At the outermost target reads, fall back to the original direct evaluator
for small, cheap uncached values. Expensive recursive certification uses eval. -/
def top (u c : List ℕ) : Option ℤ :=
  match prior u c with
  | some z => some z
  | none => extra u c

def fast := NativeChars.EndpointOracle.read top

def good (e : NativeChars.MNEntry) : Bool :=
  decide (NativeChars.EndpointOracle.step eval e.shape e.cycles = e.value)
'''
emit(N+'Oracle',['Finite26RecursiveSourceOracle'],rb)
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
    calc
      NativeChars.directEndpoint u c = NativePrefixMemo.eval u c :=
        congrFun (congrFun (NativePrefixMemo.correct_with_prior hprior).symm u) c
      _ = z := by
        cases hb : NativePrefixMemo.prior u c with
        | some a =>
          have hh : some a = some z := by simpa only [prior,hb] using h
          have ha : a = z := Option.some.inj hh
          rw [NativePrefixMemo.eval,NativeChars.RecursiveMemo.read.eq_def,hb,ha]
        | none =>
          have he : NativePrefixMemo.extra u c = some z := by simpa only [prior,hb] using h
          rw [NativePrefixMemo.eval,NativeChars.RecursiveMemo.read.eq_def,hb,he]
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

/-- The nonrecursive top-level table also agrees everywhere, including
overlapping tables and arbitrary non-partition inputs. -/
theorem fast_agrees (hprior : NativeSuffix.fitted = NativeChars.directEndpoint) :
    fast = NativeChars.directEndpoint := by
  funext u c
  have H := congrFun (congrFun (correct_with_prior hprior) u) c
  cases hb : prior u c with
  | some z =>
    simpa only [fast,NativeChars.EndpointOracle.read,top,hb,Option.getD_some,
      eval,NativeChars.RecursiveMemo.read.eq_def] using H
  | none =>
    cases he : extra u c with
    | some z =>
      simpa only [fast,NativeChars.EndpointOracle.read,top,hb,he,Option.getD_some,
        eval,NativeChars.RecursiveMemo.read.eq_def] using H
    | none => simp only [fast,NativeChars.EndpointOracle.read,top,hb,he,Option.getD_none]

#print axioms correct_with_prior
#print axioms fast_agrees'''
emit(N+'Correct',[*validated,'Finite26RecursiveSourceCorrect'],proof,extra_import='import Mathlib.Tactic.IntervalCases\n')

# Recompute the exact original finite target cuts as a self-check of generated inputs.
D=(o/'Finite26SuffixInputs.lean').read_text();zfile=json.load(open(a.plan))['files']['KiwiLean/S0047/Finite26SuffixInputs.lean'];assert git(D.encode())==zfile['checksum']
limits=dict(ast.literal_eval(re.search(r'^def limit.*? #(.+?) v\)\.toNat',D,re.M)[1]))
entries=[(tuple(ast.literal_eval(m[1])),int(m[2]),int(m[3]),int(m[4])) for m in re.finditer(r'⟨(\[[\d,]*\]),(\d+),(-?\d+),(-?\d+)⟩',D)]
assert len(entries)>=298
U=(4548152241061651982837811800191685384208384000000,4548152241036596391284693071097124033134592000000)
def truecheck(w):
 if len(w)<=6 or len(w)+3>=26 or max(2,w[1])+4<=w[0]:return 0
 cut=limits[code(w)];assert 0<cut<=len(entries)
 tr=w[0]<len(w);shape=tuple(sum(x>j for x in w) for j in range(w[0])) if tr else w
 rr=[0,0];xx=[0,0];yy=0
 for c,W,p,q in entries[:cut]:
  m=int(v(shape,c))*(-1 if tr and (26+len(c))%2 else 1);yy+=W*m*m
  for i,sig in enumerate([p,q]):rr[i]+=W*sig*m;xx[i]+=W*sig*sig
 assert all(rr[i]>0 and (U[i]-xx[i])*(math.factorial(26)-yy)<rr[i]*rr[i] for i in [0,1]),(w,cut)
 return cut
sizes=[[truecheck(w) for w in W] for W in rows]
assert sum(sum(1 for t in s if t) for s in sizes)==280
assert sum(sum(s) for s in sizes)==4483
# Each shape's two-sided inequality is certified by reduction against the same
# canonical weights, cut and M-N values. Keep cells separate for nontrivial cuts.
blocks=[]
for i,(W,S) in enumerate(zip(rows,sizes)):
 defs='def trows'+str(i)+' : List (List ℕ) := ['+','.join(L(c) for c in W)+']\n'
 defs+='\n'.join('private theorem cell_'+str(i)+'_'+str(j)+' : NativeSuffix.targetFor fast '+L(c)+' = true := by decide +kernel' for j,c in enumerate(W))+'\n'
 defs+=f'theorem block_{i} : trows{i}.all (NativeSuffix.targetFor fast) = true := by\n'
 defs+=f'  simp only [trows{i},List.all_cons,List.all_nil,'+','.join('cell_'+str(i)+'_'+str(j) for j in range(len(W)))+',Bool.and_true]'
 n=N+'Block'+str(i);emit(n,[N+'Oracle','Finite26SuffixInputs'],defs);blocks.append(n)
claim='''theorem prefix_targets (hprior : NativeSuffix.fitted = NativeChars.directEndpoint) :
    ((NativeWeights.quickPartitionRows 26 26).take 287).all (NativeSuffix.targetFor NativeChars.directEndpoint) = true := by
  have cover : (NativeWeights.quickPartitionRows 26 26).take 287 = '''+' ++ '.join(f'trows{i}' for i in range(len(rows)))+''' := by decide +kernel
  rw [←fast_agrees hprior,cover]
  simp only [List.all_append,'''+','.join(f'block_{i}' for i in range(len(rows)))+''',Bool.and_true]

#print axioms prefix_targets'''
emit(N+'Complete',[N+'Correct',*blocks],claim)
orig=(o/'Finite26SuffixJoin.lean').read_text()
assert git(orig.encode())==pr['KiwiLean/S0047/Finite26SuffixJoin.lean']['checksum']
compat=orig[orig.index('def convert'):orig.index('private theorem src_eq')]+orig[orig.index('private theorem trg_eq'):orig.index('private theorem prefix_cover')]
final=orig[orig.index('theorem narrow :'):orig.index('\nend\nend KiwiLean')]
f0=final.index('  · apply sparse_source');f1=final.index('  · exact order_valid');final=final[:f0]+'  · exact NativePrefixMemo.table_genuine\n  · exact NativePrefixMemo.actual_energies\n'+final[f1:]
agg='''private theorem all_trg : (quickPartitionRows 26 26).all targetCheck = true := by
  rw [trg_eq,←List.take_append_drop 287 (quickPartitionRows 26 26),List.all_append]
  exact Bool.and_eq_true.mpr ⟨NativeTargetMemo.prefix_targets NativeSuffix.fitted_eq,NativeSuffix.all_tr⟩'''
body='open OAI.Saxl OAI.Saxl.Columns YoungDiagram Finset FiniteCore\nset_option maxHeartbeats 0\nset_option maxRecDepth 35000\n\n'+compat+'\n'+agg+'\n\n\n'+final
emit(N+'Optimal',[N+'Complete','Finite26RecursiveSourcePhysical','Finite26SuffixComplete','Finite26ScopedNarrow','FiniteAtlas22'],body,alt='KiwiLean.S0047.FiniteAtlas26.NativeMemoJoin')
assert a.manifest
a.manifest.write_text(json.dumps({'format':1,'canonical_pin':'901802aa44bd2666f1bb168f94a367f88b36299f','source_blobs':dg,'substitution':{'prefix_rows':287,'nontrivial_two_sign_tests':280,'actual_target_reads':4483,'original_ready_roots':119,'additional_internal_cited_states':original_seeds,'internal_and_top_cached':len(T),'prior_suffix_states':2309,'prior_source_states':186,'original_physical_source_tree_or_target_proof_modules_needed':0,'catalogue_groups':len(rows),'local_certificates':certs,'pilot_bucket_index':[ib,ix],'maximum_symbolic_step':maximum,'total_symbolic_work':work},'status':'source plan only until native replay','physical_endpoint':'KiwiLean.S0047.FiniteAtlas26.NativeMemoJoin.degree_26_optimal'},indent=2,sort_keys=True)+'\n')
print('Target-prefix build:',len(dg),'modules;',len(tab),'buckets;',len(T),'extra entries including the expensive roots; pilot',ib,ix, flush=True)
