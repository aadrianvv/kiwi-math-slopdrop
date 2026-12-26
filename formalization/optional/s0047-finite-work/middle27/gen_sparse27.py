"""Generate bounded honest character reads for the 336-class degree-27 witness.
Usage: python gen_sparse27.py PATH/TO/KiwiLean/S0047
Output modules use ordinary `decide +kernel`, never native_decide or assumed tables.
"""
from sparse27 import data,CUTOFF
from target_fiber import cache
from pathlib import Path
import sys

def nodes(l,r):
 return mn_work(l,r)
@cache
def mn_work(l,r):
 if not r or r[0]==1 or sum(r)<=10:return 1
 k,*rest=r;b=tuple(v+len(l)-i-1 for i,v in enumerate(l));s=1
 for i,x in enumerate(b):
  y=x-k
  if y<0 or y in b:continue
  q=sorted(b[:i]+b[i+1:]+(y,),reverse=True);v=tuple(z for j,t in enumerate(q) if (z:=t-len(l)+j+1)>0);s+=mn_work(v,tuple(rest))
 return s

def fmt(r):return '['+','.join(map(str,r))+']'
def rrlist(r):return '['+','.join(map(fmt,r))+']'
def emit(D):
 rr,w,s,ds,T,Q,nums=data();Tset=set(T);cats=[[]];score=0
 for j in T:
  z=nodes((14,13),rr[j]);
  if cats[-1] and (len(cats[-1])>=14 or score+z>900):cats.append([]);score=0
  cats[-1].append(j);score+=z
 names=[f'Middle27SparseTest{k:02d}' for k in range(len(cats))];nmods=len(names);hdr='namespace KiwiLean.S0047.Middle27Sparse\nset_option maxHeartbeats 0\nset_option maxRecDepth 35000\n';foot='end KiwiLean.S0047.Middle27Sparse\n';(D/'Middle27SparseData.lean').write_text('''import KiwiLean.S0047.Middle27TrueArithmetic
namespace KiwiLean.S0047.Middle27Sparse
open Middle27True

def cap (u : Multiset ℕ) := Nat.sqrt (den u)
def want (r : List ℕ) : Bool :=
  let u := cutType r
  decide ((25194 < cap u ∧ eps u ≠ -1) ∨ 51501356673821010807561171901440000 ≤ weight u*(cap (squareType u))^2)

def trueRead (r : List ℕ) := decide (value r = Middle27Single.edgeRow r)
''' + ''.join(f'def block{k} : List (List ℕ) := {rrlist([rr[j] for j in v])}\n' for k,v in enumerate(cats))+ 'def selected : List (List ℕ) := '+' ++ '.join(f'block{k}' for k in range(nmods))+'\n'+foot)
 for k,(name,group) in enumerate(zip(names,cats)):
  (D/(name+'.lean')).write_text('import KiwiLean.S0047.Middle27SparseData\n'+hdr+f'theorem block_ok_{k} : (block{k}).all trueRead = true := by decide +kernel\n#print axioms block_ok_{k}\n'+foot)
 for k in range(1,28):
  keep=[rr[i] for i in T if rr[i][0]==k];vs=[i for i in range(len(rr)) if rr[i][0]==k];e=sum(w[i]*( __import__('target_fiber').two_col(rr[i],13,27)**2) for i in vs if i in Tset);u=sum(w[i]*ds[s[i]]**2 for i in vs if i not in Tset);
  (D/f'Middle27SparseFoot{k:02d}.lean').write_text('import KiwiLean.S0047.Middle27SparseData\n'+hdr+f'def part{k} : List (List ℕ) := {rrlist(keep)}\ntheorem filter_{k} : (Middle27Single.range27 {k}).filter want = part{k} := by decide +kernel\ntheorem known_{k} : (part{k}.map (fun r => (Middle27True.weight (Middle27True.cutType r):ℤ)*(Middle27Single.edgeRow r)^2)).sum = {e} := by decide +kernel\ntheorem unknown_{k} : ((Middle27Single.range27 {k}).map fun r => if want r then (0:ℕ) else Middle27True.weight (Middle27True.cutType r)*(cap (Middle27True.squareType (Middle27True.cutType r)))^2).sum = {u} := by decide +kernel\n'+foot)
 body=''.join('import KiwiLean.S0047.'+s+'\n' for s in names)+hdr+'theorem all_true_reads : selected.all trueRead = true := by\n  simp only [selected,List.all_append,'+', '.join(f'block_ok_{k}' for k in range(nmods))+', Bool.and_true]\n#print axioms all_true_reads\n'+foot;(D/'Middle27SparseReads.lean').write_text(body)
 print('true read blocks:',nmods,'number of target calls',len(T),'recursive endpoint nodes',sum(nodes((14,13),rr[j]) for j in T),'largest group',max(sum(nodes((14,13),rr[j]) for j in v) for v in cats))

if __name__=='__main__':emit(Path(sys.argv[1]))
