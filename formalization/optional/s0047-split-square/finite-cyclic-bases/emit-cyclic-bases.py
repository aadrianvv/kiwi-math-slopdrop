"""Generate ordinary Lean data plus independently checked chunks from the fixed small staircase proof tree; this script is not trusted."""
import sys,json
from pathlib import Path
D=Path('/tmp/kiwi-lean-dec22');B=D/'S0047-strict';C=D/'formalization/KiwiLean/S0047';data=json.loads((B/'experiments/staircase-8-9-cert.json').read_text())
ns='KiwiLean.S0047.BaseCert'
def pr(name,imports,body):
 (C/(name+'.lean')).write_text(''.join('import KiwiLean.S0047.'+k+'\n' for k in imports)+'namespace '+ns+'\nnoncomputable section\nset_option maxHeartbeats 9500000\nset_option maxRecDepth 35000\n'+body+'\nend\nend '+ns+'\n')
def rows(a):return '['+','.join(map(str,a))+']'
def key(e):
 a=0
 for b in e[1]:a=2**b*a+1
 return 2*a+(e[2]==1)
def boolbit(p):return 'true' if p==1 else 'false'
def fmtReason(r):
 z=r[0];return {'H':'.one','B':'.four','D':'.dom','C':'.column','K':'.kernel'}[z]+((' '+(rows(r[1]) if isinstance(r[1],list) else str(r[1]))) if len(r)>1 else '')
def fmtE(e):return '⟨'+rows(e[1])+','+boolbit(e[2])+','+fmtReason(e[3])+'⟩'
allgroups=[];levelnames=[];cgroups={}
for m in range(2,9):
 data_m=sorted((e for e in data['lower'] if e[0]==m),key=key)
 assert len({key(e) for e in data_m})==len(data_m)
 groups=[];check=[];no=0
 for j in range(0,len(data_m),120):
  nam='CyclicDeckData%02d_%02d'%(m,j//120);body='';sg=[]
  for k in range(j,min(j+120,len(data_m)),8):
   g='d%02d_%03d'%(m,no);no+=1;rows_e=data_m[k:min(k+8,j+120,len(data_m))]
   body+=f'def {g} : List Entry := ['+',\n  '.join(map(fmtE,rows_e))+']\n';sg.append(g);groups.append(g)
  pr(nam,['CyclicBaseDAG'],body);allgroups.append(nam);check.append((nam,sg))
 cgroups[m]=check
 body=f'def deck{m} : List Entry := '+' ++ '.join(groups)+'\n'
 pr('CyclicDeckLevel'+str(m),[q[0] for q in check],body)
 levelnames.append('CyclicDeckLevel'+str(m))
tab='def decks : ℕ→List Entry\n'+''.join(f'  | {m}=>deck{m}\n' for m in range(2,9))+'  | _=>[]\n'
pr('CyclicDeckTables',levelnames,tab)
def make_check_tables():
 inds=[]
 for m in range(2,9):
  chunks=[];l=[]
  for k,(g,gs) in enumerate(cgroups[m]):
   name=f'CyclicDeckCheck{m:02d}_{k:02d}';bn='\n'.join(f'theorem c{x} : {x}.all (pointOK decks {m})=true:=by decide' for x in gs)
   pr(name,['CyclicDeckTables'],bn);chunks.append(name);l+=['c'+x for x in gs]
  name='CyclicDeckCorrect'+str(m);pr(name,chunks,f'theorem deckChecked{m} : deck{m}.all (pointOK decks {m})=true:=by\n  simp only [deck{m},List.all_append,'+','.join(l)+',Bool.and_true]');inds.append(name)
 body='theorem cert_decks (m:ℕ):DeckSound m (decks m):=by\n  apply all_decks\n  intro h\n  by_cases small:h≤8\n  · interval_cases h <;> first | rfl | exact deckChecked2 | exact deckChecked3 | exact deckChecked4 | exact deckChecked5 | exact deckChecked6 | exact deckChecked7 | exact deckChecked8\n  · have eq:h=9+(h-9):=by omega\n    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (show 9≤h by omega)\n    rw [Nat.add_comm];rfl\n#print axioms cert_decks'
 pr('CyclicDeckCorrect',inds,body)
make_check_tables()
def solve_tree(m,T):
  n=m*(m+1)//2;nodes=[]
  def add(t,l,u):
   i=len(nodes);nodes.append(None)
   if t[0]==0:
    _,a,b,x,y=t
    l1=l;u1=f'(upperCut {u} {a} {b})';l2=f'(lowerCut {l} {a} {b+1})';u2=u
    i1,w1=add(x,l1,u1);i2,w2=add(y,l2,u2);w=1+w1+w2;child=(i1,i2)
   else:w=1;child=()
   nodes[i]=(t,l,u,w,child);return i,w
  root,_=add(T,'startLo',f'(fun _=>tri {m})')
  def expr(i):
   t,l,u,w,k=nodes[i];tag=t[0]
   if tag==0:return f'(.fork {t[1]} {t[2]} {expr(k[0])} {expr(k[1])})'
   if tag==1:return f'(.kernel {t[1]} {rows(t[2])} {rows(t[3])})'
   if tag==2:return '.critical'
   return '('+('.one ' if tag==3 else '.four ')+rows(t[1])+')'
  def label(i):return f'bt{m}_{i:04d}'
  leaves=[];branches=[]
  def parts(i):
   if nodes[i][3]<=13:leaves.append(i);return
   for j in nodes[i][4]:parts(j)
   branches.append(i)
  parts(root)
  def claim(i):
    t,l,u,w,c=nodes[i]
    return f'checkTree {m} (doubleEntry deck{m-1}) (doubleEntry deck{m-2}) {l} {u} {label(i)}=true'
  files=[]
  for j in range(0,len(leaves),16):
   pname=f'CyclicTree{m}Block{j//16:02d}';bd=''
   for i in leaves[j:j+16]:
    bd+=f'def {label(i)} : Cover:={expr(i)}\ntheorem c{label(i)} : {claim(i)}:=by decide\n'
   pr(pname,['CyclicDeckTables'],bd);files.append(pname)
  stage='CyclicTree'+str(m)+'Join';body=''
  for i in branches:
   t,_,_,_,(a,b)=nodes[i];body+=f'def {label(i)} : Cover := .fork {t[1]} {t[2]} {label(a)} {label(b)}\ntheorem c{label(i)} : {claim(i)}:=Bool.and_eq_true.mpr ⟨c{label(a)},c{label(b)}⟩\n'
  body+=f'theorem level_{m} : Cut.CyclicRegularLevel {m}:=level_of_tree (h:={m-2}) (by decide) _ _\n  (fun _=>doubleEntry_sound (cert_decks {m-1})) (fun _=>doubleEntry_sound (cert_decks {m-2})) {label(0)} c{label(0)}\n#print axioms level_{m}'
  pr(stage,files+['CyclicDeckCorrect'],body)
  return [len(nodes),len(leaves),len(files)]
print('Cyclic tree packs',*[solve_tree(8+i,t) for i,t in enumerate(data['bases'])])
pr('CyclicBaseComplete',['CyclicTree8Join','CyclicTree9Join'],'theorem genuine_regular_staircases : ∀m:ℕ,8≤m→Cut.CyclicRegularLevel m:=Cut.regular_from_eight_nine level_8 level_9\n#print axioms genuine_regular_staircases')
