"""Combine small independent character checks three at a time (measured original pilot 4.93 s)."""
from pathlib import Path
import sys
D=Path(sys.argv[1])
ps=sorted(D.glob('Middle27SparseTest[0-9][0-9].lean'))
assert len(ps)==40
names=['Middle27SparseTest00'];pr='namespace KiwiLean.S0047.Middle27Sparse\nset_option maxHeartbeats 0\nset_option maxRecDepth 35000\n';end='end KiwiLean.S0047.Middle27Sparse\n'
for i in range(1,len(ps),3):
 ids=range(i,min(i+3,len(ps)))
 name=f'Middle27SparseRun{i:02d}';names.append(name)
 ss='import KiwiLean.S0047.Middle27SparseData\n'+pr+''.join(f'theorem block_ok_{k} : (block{k}).all trueRead = true := by decide +kernel\n#print axioms block_ok_{k}\n' for k in ids)+end
 (D/(name+'.lean')).write_text(ss)
p=D/'Middle27SparseReads.lean'
content=p.read_text();p.write_text(''.join(f'import KiwiLean.S0047.{name}\n' for name in names)+content[content.index('namespace '):])
