#!/usr/bin/env python3
"""Group existing eight-row certificates into bounded kernel jobs. Preserve exactly
the proof statements and the exhaustive aggregate, not just its cardinality. Run
after gen26fair; new unique filenames leave any already running job unmodified."""
from pathlib import Path
import os,re
base=Path(os.environ['KIWI_CERT_OVERLAY'])/'KiwiLean/S0047'
def pack(start=2):
 nold=nnew=0
 for q in range(start,64):
  agg=base/f'FiniteOracle26Validated{q}.lean'
  old=agg.read_text()
  dirs=re.findall(r'^import KiwiLean.S0047.(\w+)$',old,re.M)
  if any('Pack' in d for d in dirs):continue
  assert all(d.startswith(f'FiniteOracle26Checked{q}') for d in dirs),(q,dirs)
  blocks=[]
  for d in dirs:
   txt=(base/(d+'.lean')).read_text()
   blocks += re.findall(rf'^theorem cert_{q}_(\d+) (.+?)$',txt,re.M)
  assert [int(i) for i,t in blocks]==list(range(len(blocks))),q
  out=[]
  # 24-row leaf 6.02s. 72–80 row jobs group 9–10 literal subproofs.
  # Build cells are immutable; try to balance high-cost row ranges on the table.
  ngroups=(len(blocks)+9)//10
  for j in range(ngroups):
   group=blocks[j*len(blocks)//ngroups:(j+1)*len(blocks)//ngroups]
   mod=f'FiniteOracle26Pack{q}Cell{j}';out.append(mod)
   body='import KiwiLean.S0047.FiniteOracle26Tables\n\nnamespace KiwiLean.S0047.FiniteAtlas26.NativeChars\nnoncomputable section\nset_option maxHeartbeats 0\nset_option maxRecDepth 35000\n\n'+''.join(f'theorem cert_{q}_{i} {t}\n' for i,t in group)+'\nend\nend KiwiLean.S0047.FiniteAtlas26.NativeChars\n'
   p=base/(mod+'.lean'); ptmp=p.with_suffix('.partial');ptmp.write_text(body);ptmp.replace(p)
  new=''.join('import KiwiLean.S0047.'+mod+'\n' for mod in out)+'\n'+old[old.index('namespace '):]
  assert new[new.index('theorem valid'):]==old[old.index('theorem valid'):]
  ptmp=agg.with_suffix('.partial');ptmp.write_text(new);ptmp.replace(agg)
  nold+=len(dirs);nnew+=len(out)
 print('Old dependency leaves',nold,'new bounded leaves',nnew)
if __name__=='__main__':pack()
