#!/usr/bin/env python3
"""Re-use canonical Entry.Valid while splitting the 298-class verification
into bounded packages. All theorems use the actual representation-theoretic
quantity, not a surrogate; only proof scheduling is changed."""
from pathlib import Path
import os,re
base=Path(os.environ['KIWI_CERT_OVERLAY'])/'KiwiLean/S0047'
def materialize():
 f=base/'Finite26CompactEntries.lean'
 src=f.read_text()
 if '.Finite26EntryFacts' in src:return
 imports,rest=src.split('namespace KiwiLean.S0047.FiniteAtlas26.Compact\n',1)
 head,tail=rest.split('theorem verified :',1)
 tok='abbrev X := NativeWeights.X\n'
 pre,definitions=head.split(tok,1)
 nm='namespace KiwiLean.S0047.FiniteAtlas26.Compact\n'
 foot='\nend\nend KiwiLean.S0047.FiniteAtlas26.Compact\n'
 def publish(n,s):
  dst=base/(n+'.lean');tem=dst.with_suffix('.partial');tem.write_text(s);tem.replace(dst)
 canon_imports='\n'.join(l for l in imports.splitlines() if l.strip() and 'Finite26DirectAgrees' not in l)+'\n\n'
 prefix=nm+pre
 publish('Finite26EntryData',canon_imports+prefix+tok+definitions+foot)
 const='fun e => decide (FiniteCore.Entry.Valid 26 X e)'
 chunks=[(j, min(25,298-j)) for j in range(0,298,25)]
 def sl(r):
  j,k=r;return f'((entries.drop {j}).take {k})'
 qs=[]
 for q in range(0,len(chunks),2):
  name=f'Finite26EntryFacts{q//2}';qs.append(name)
  proofs=''
  for j,k in chunks[q:q+2]:
   proofs+=f'theorem classFacts{j} : {sl((j,k))}.all ({const}) = true := by decide +kernel\n'
  publish(name,'import KiwiLean.S0047.Finite26EntryData\n\n'+prefix+proofs+foot)
 body='theorem verified : Checked 26 X entries := by\n  apply checked_of_sort\n  · have decomp : entries = '+' ++ '.join(map(sl,chunks))+' := by rfl\n    rw [decomp]\n    simp only [List.all_append,'+','.join(f'classFacts{j}' for j,k in chunks)+',Bool.and_true]\n  · decide +kernel\n'
 body+='\ntheorem converted_good'+tail.split('\ntheorem converted_good',1)[1]
 fim='import KiwiLean.S0047.Finite26DirectAgrees\n'+''.join('import KiwiLean.S0047.'+q+'\n' for q in qs)+'\n'
 publish('Finite26CompactEntries',fim+prefix+body)
if __name__=='__main__':materialize()
