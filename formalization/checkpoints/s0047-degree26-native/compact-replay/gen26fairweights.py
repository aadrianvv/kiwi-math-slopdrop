#!/usr/bin/env python3
"""Bound the remaining class-energy compilations; existing kernel receipts for 0-17 stay exact."""
from gen26 import *
from gen26weights import wrap

def fairweights():
 allrows=[P[j:j+8] for j in range(0,len(P),8)]
 for q in range(18,31):
  proofs=[]; ids=list(range(10*q,min(10*q+10,len(allrows))))
  for i in range(0,len(ids),3):
   name=f'Finite26Weight{q}Part{i//3}';proofs.append(name);body=''
   for j in ids[i:i+3]:
    vs=allrows[j];vsums=tuple(map(sum,zip(*map(sums,vs))))
    body+=f'def rows{j} : List (List ℕ) := '+('['+','.join(L(v) for v in vs)+']')+'\n'
    for tag,term,k in [('norm','sourceTerm 26 X',0),('pos','finiteEnergyTerm 26 X true',1),('neg','finiteEnergyTerm 26 X false',2)]:
     body+=f'theorem {tag}{j} : (rows{j}.map ({term})).sum = ({vsums[k]} : ℤ) := by decide +kernel\n'
   txt=wrap(body).replace('import Mathlib.GroupTheory.Perm.Centralizer\nimport Mathlib.Data.List.Sort','import KiwiLean.S0047.FiniteOracle26NativeWeights');(out/(name+'.lean')).write_text(txt)
  (out/(f'FiniteOracle26WeightBatch{q}.lean')).write_text(''.join(f'import KiwiLean.S0047.{x}\n' for x in proofs)+'\n/-! Bounded exact class norm and signed-energy slices. -/\n')
if __name__=='__main__':fairweights()
