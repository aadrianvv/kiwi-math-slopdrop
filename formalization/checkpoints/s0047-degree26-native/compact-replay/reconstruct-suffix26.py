#!/usr/bin/env python3
"""Generate the part missing after finite-atlas blocks 0–6 at 901802aa.
Run reconstruct26.py first on the pinned original baseline. The work checkout
at KIWI_FORMALIZATION must additionally contain the published seven n=26 blocks.
Generates only additive Lean modules. Python checks are diagnostics; not axioms."""
import hashlib,json
from gen26 import *
from gen26targets import span
if not __debug__: raise RuntimeError('Run without -O')
N='Finite26Suffix'; ns='FiniteAtlas26.NativeSuffix'
made=[]
def emit(suf,mods,body,space=ns,im=''):
 name=N+suf
 prefix=im+''.join('import KiwiLean.S0047.'+q+'\n' for q in mods)
 text=prefix+'\nnamespace KiwiLean.S0047.'+space+'\nnoncomputable section\nset_option maxHeartbeats 0\nset_option maxRecDepth 35000\n\n'+body+'\nend\nend KiwiLean.S0047.'+space+'\n'
 (out/(name+'.lean')).write_text(text)
 made.append(name)
def git(blob):return hashlib.sha1(b'blob '+str(len(blob)).encode()+b'\0'+blob).hexdigest()
old=[]; prefix_sha={}
for i in range(7):
 name='FiniteAtlas26Block'+str(i); b=(root/(name+'.lean')).read_bytes(); s=b.decode()
 prefix_sha[name]=git(b)
 for j,L0 in re.findall(r'^def rows(\d+) : List \(List ℕ\) := (\[.*\])$',s,re.M):
  assert len(old)==int(j) and 'theorem src'+j+' :' in s and 'theorem trg'+j+' :' in s
  old.append([tuple(x) for x in ast.literal_eval(L0)])
prefix=sum(old,[]); assert len(old)==62 and len(prefix)==287 and prefix==P[:287]
suffix=P[len(prefix):]; need2=collections.Counter()
for v in suffix:
 if X(v):need2[src,v]+=1
 if not exempt(v):
  z=trans(v) if len(v)>v[0] else v
  for c,*_ in order[:lim[code(v)]]:need2[z,c]+=1
nodes2=set()
def follow(u,c):
 if (u,c) in nodes2:return
 nodes2.add((u,c))
 if sum(c)>10 and c[0]>1:
  for v,_ in geom(u,c[0]):follow(v,c[1:])
for u,c in need2:follow(u,c)
B=16; bkt=[[] for _ in range(B)]
for u,c in sorted(nodes2,key=lambda uc:key(*uc)):
 if cost(u,c)>8:bkt[((code(u)*113+code(c)*727)%4093)%B].append((u,c))
assert (len(need2),len(nodes2),sum(map(len,bkt)))==(1977,8620,2309)
def join(a):return ','.join(a)
for group in range(2):
 txt=''
 for i in range(8*group,8*group+8):
  txt+=f'def tab{i} : Array NativeChars.MNEntry := #[\n'+',\n'.join(f'  ⟨{L(u)},{L(c)},{val(u,c)},{key(u,c)}⟩' for u,c in bkt[i])+']\n\n'
 emit('Rows'+str(group),['FiniteOracle26NativeChars'],txt)
body='def table : ℕ → Array NativeChars.MNEntry\n'+''.join(f'  | {i} => tab{i}\n' for i in range(B))+'  | _ => #[]\n'
body+='''
def bucket (u c : List ℕ) := ((NativeChars.tenPartCode u * 113 + NativeChars.tenPartCode c * 727) % 4093) % 16
def cache : NativeChars.MNCache := fun u c => NativeChars.indexedMN (table (bucket u c)) 11 u c
def fitted := NativeChars.EndpointOracle.read cache
def good (e : NativeChars.MNEntry) : Bool :=
  decide (NativeChars.EndpointOracle.step fitted e.shape e.cycles = e.value)
'''
emit('Oracle',[N+'Rows0',N+'Rows1'],body)
for i,nodesi in enumerate(bkt):
 tab='tab'+str(i); lens=(len(nodesi)+7)//8; segments=[]; certs=[]
 for k in range(0,lens,3):
  body=''; nm='Checks'+str(i)+'P'+str(k//3); segments.append(N+nm)
  for t in range(k,min(k+3,lens)):
   cert=f'cert_{i}_{t}';certs.append(cert)
   body+=f'theorem {cert} : (({tab}.toList.drop {8*t}).take 8).all good = true := by decide +kernel\n'
  emit(nm,[N+'Oracle'],body)
 body=f'theorem valid{i} : {tab}.toList.all good = true := by\n'
 body+=f'  have h : {tab}.toList = '+' ++ '.join(f'(({tab}.toList.drop {8*t}).take 8)' for t in range(lens))+' := by decide +kernel\n'
 body+='  rw [h]\n  simp only [List.all_append,'+join(certs)+',Bool.and_true]\n'
 emit('Validated'+str(i),segments,body)
body='''theorem fitted_eq : fitted = NativeChars.directEndpoint := by
  apply NativeChars.EndpointOracle.read_eq
  intro u c z hz
  obtain ⟨e,he,h1,h2,h3⟩ := NativeChars.indexedMN_cited (table (bucket u c)) 11 hz
  have allgood : (table (bucket u c)).toList.all good = true := by
    have hb : bucket u c < 16 := Nat.mod_lt _ (by decide)
    generalize bucket u c = j at hb ⊢
    interval_cases j
'''+''.join('    · exact valid'+str(i)+'\n' for i in range(B))+'''  have ok := of_decide_eq_true (List.all_eq_true.mp allgood e (by simpa using he))
  simpa only [h1,h2,h3] using ok

#print axioms fitted_eq
'''
emit('Correct',[N+'Validated'+str(i) for i in range(B)],body,im='import Mathlib.Tactic.IntervalCases\n')
data=[span('FiniteShortPrefix','def turnedRows','theorem turnedRows_eq'),span('PrefixPairDataCore','def rowNeedsBoth','def prefixAt'),span('FiniteListCertificate','structure Entry','def Entry.Valid'),span('FiniteListCertificate','def Entry.value','def Checked'),span('FiniteListCertificate','def listGood','theorem list_good'),span('FiniteOffPrefix','def sixOffCheck','theorem narrow_of_six_off'),span('FiniteAtlas26Data','def source :','def order'),span('FiniteAtlas26Data','def limit (','theorem source_rows')]
data[3]=data[3].replace('F : RowEvaluator','F : NativeChars.RowEvaluator')
data[4]=data[4].replace('F : RowEvaluator','F : NativeChars.RowEvaluator')
data[-1]=data[-1].replace('hintValue','NativeWeights.hintValue')
body='open NativeChars (readRow)\nopen NativeWeights (rowCutType)\n\n'+'\n\n'.join(data)+'\n'
body+='''
def sourceFor (F : NativeChars.RowEvaluator) (v : List ℕ) : Bool :=
  let x := NativeWeights.X (rowCutType v)
  decide (x = 0) || decide (x = F source v)

def targetFor (F : NativeChars.RowEvaluator) :=
  sixOffCheck 26 4 (listCheck 26 F NativeWeights.U entries limit)

abbrev sourceOK := sourceFor fitted
abbrev targetOK := targetFor fitted
'''
emit('Inputs',[N+'Oracle','FiniteOracle26NativeWeights'],body)
# Group in stable chunks of eight, four subgroups per leaf file. Pull the
# nine slowest rows into separate kernel proofs so a file cannot hide a cap failure.
groups=[suffix[i:i+8] for i in range(0,len(suffix),8)]
blocks=[]
for base in range(0,len(groups),4):
 num=base//4; txt=''
 for t in range(base,min(len(groups),base+4)):
  G=groups[t]; nm='srows'+str(t); txt+=f'def {nm} : List (List ℕ) := ['+join(L(v) for v in G)+']\n'
  txt+=f'theorem src{t} : {nm}.all sourceOK = true := by decide +kernel\n'
  length=sum(lim[code(v)] for v in G if not exempt(v))
  if length>=12:
   hs=[]
   for j,v in enumerate(G):
    th=f'tr{t}_{j}';hs.append(th);txt+=f'private theorem {th} : targetOK {L(v)} = true := by decide +kernel\n'
   txt+=f'theorem tr{t} : {nm}.all targetOK = true := by\n  simp only [{nm},List.all_cons,List.all_nil,'+join(hs)+',Bool.and_true]\n'
  else:txt+=f'theorem tr{t} : {nm}.all targetOK = true := by decide +kernel\n'
 rng=range(base,min(len(groups),base+4));txt+=f'\ndef slab{num} := '+' ++ '.join('srows'+str(x) for x in rng)+'\n'
 for nm,pref in [('sourceOK','src'),('targetOK','tr')]:
  txt+=f'theorem slab_{pref}{num} : slab{num}.all {nm} = true := by\n  simp only [slab{num},List.all_append,'+join(pref+str(t) for t in rng)+',Bool.and_true]\n'
 block='Block'+str(num); blocks.append(N+block); emit(block,[N+'Inputs'],txt)
nsb=len(blocks)
cover='(NativeWeights.quickPartitionRows 26 26).drop 287'
body=f'theorem cover : {cover} = '+' ++ '.join('slab'+str(k) for k in range(nsb))+' := by decide +kernel\n\n'
for pred,pf in [('sourceFor','src'),('targetFor','tr')]:
 body+=f'theorem all_{pf} : ({cover}).all ({pred} NativeChars.directEndpoint) = true := by\n  rw [←fitted_eq,cover]\n  simp only [List.all_append,'+join(f'slab_{pf}{k}' for k in range(nsb))+',Bool.and_true]\n\n'
body+='#print axioms all_src\n#print axioms all_tr\n'
emit('Complete',[N+'Correct',*blocks],body)
# Import the seven actual original prefix proofs only at the final join.
q='open OAI.Saxl OAI.Saxl.Columns YoungDiagram Finset FiniteCore\n'
body=q+'''def convert (e : NativeSuffix.Entry) : FiniteCore.Entry := ⟨e.rows,e.weight,e.sym,e.alt⟩

private theorem converted_good (L : List NativeSuffix.Entry) (v : List ℕ) (p : Bool) :
    FiniteCore.listGood 26 NativeChars.directEndpoint U (L.map convert) v p =
    NativeSuffix.listGood 26 NativeChars.directEndpoint NativeWeights.U L v p := by
  simp only [FiniteCore.listGood,NativeSuffix.listGood,List.map_map]
  rfl

private theorem converted_check (L : List NativeSuffix.Entry) (v : List ℕ) :
    FiniteCore.listCheck 26 NativeChars.directEndpoint U (L.map convert) limit v =
    NativeSuffix.listCheck 26 NativeChars.directEndpoint NativeWeights.U L NativeSuffix.limit v := by
  simp only [FiniteCore.listCheck,NativeSuffix.listCheck,←List.map_take,converted_good]
  rfl

private theorem src_eq : sourceCheck = NativeSuffix.sourceFor NativeChars.directEndpoint := by
  unfold sourceCheck sourceHint NativeSuffix.sourceFor
  rw [←Compact.direct_agrees]
  rfl

private theorem trg_eq : targetCheck = NativeSuffix.targetFor NativeChars.directEndpoint := by
  have he : NativeSuffix.entries.map convert = entries := rfl
  funext v
  unfold targetCheck NativeSuffix.targetFor
  rw [←Compact.direct_agrees,←he]
  change (if v.length ≤ 6 ∨ 26 ≤ v.length+3 ∨ max 2 (readRow v 1)+4 ≤ readRow v 0
      then true else _) = (if _ then true else _)
  split
  · rfl
  · exact converted_check NativeSuffix.entries v

'''
body+='private theorem prefix_cover : (quickPartitionRows 26 26).take 287 = '+' ++ '.join('rows'+str(k) for k in range(len(old)))+' := by decide +kernel\n'
for pred,pf,sf,eq in [('sourceCheck','src','src','src_eq'),('targetCheck','trg','tr','trg_eq')]:
 body+=f'private theorem all_{pf} : (quickPartitionRows 26 26).all {pred} = true := by\n  have hp : ((quickPartitionRows 26 26).take 287).all {pred} = true := by\n    rw [prefix_cover]\n    simp only [List.all_append,'+join(pf+str(k) for k in range(len(old)))+',Bool.and_true]\n'
 body+=f'  rw [←List.take_append_drop 287 (quickPartitionRows 26 26),List.all_append,hp,Bool.true_and,{eq}]\n  exact NativeSuffix.all_{sf}\n\n'
body+='''theorem narrow : Narrow 16 4 := by
  apply Compact.narrow_of_checks directEndpoint (directEndpoint_correct 26) X U
    order limit
  · apply sparse_source (n:=26) (canonicalTableau _ (finiteSource_card 16)) X
    · exact NativeWeights.complete_norm
    · rw [source_rows]
      exact all_src
  · intro p
    rw [class_energy_ordered]
    cases p
    · exact NativeWeights.complete_neg
    · exact NativeWeights.complete_pos
  · exact order_valid
  · change (quickPartitionRows 26 26).all (Compact.sixOffCheck 26 4
      (shortPairCheck 26 directEndpoint X U (entries.map FiniteCore.Entry.cls) limit)) = true
    rw [FiniteCore.check_eq verified]
    exact all_trg

theorem degree_26_optimal (a : Tableau 26 (finiteSource 16)) : OptimalSplitSource a := by
  apply FiniteCore.strip_step 10 _ _ a
  · have E : FiniteCore.stripDonor 10 = 12 := by decide +kernel
    rw [E]
    exact FiniteAtlas22.degree_22_optimal _
  · have E : FiniteCore.stripGap 10 = 4 := by decide +kernel
    rw [E]
    exact narrow

#print axioms degree_26_optimal
'''
emit('Join',[N+'Complete','FiniteOracle26WeightsComplete','Finite26ScopedNarrow','Finite26DirectAgrees','FiniteAtlas22',*['FiniteAtlas26Block'+str(i) for i in range(7)]],body,space='FiniteAtlas26.NativeSuffixJoin')
manifest={'format':1,'prefix':[len(old),len(prefix)],'suffix':{'rows':len(suffix),'used':sum(not exempt(v) for v in suffix),'nonzeroSource':sum(bool(X(v)) for v in suffix),'targetReads':sum(lim[code(v)] for v in suffix if not exempt(v)),'queries':len(need2),'nodes':len(nodes2),'cached':sum(map(len,bkt))},'prefix_blobs':prefix_sha,'source_blobs':{n:git((out/(n+'.lean')).read_bytes()) for n in made}}
print(json.dumps({k:v for k,v in manifest.items() if not k.endswith('blobs')},sort_keys=True),'generated',len(made),'additive modules')
if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
