#!/usr/bin/env python3
"""Split each independently kernel-verified cache bucket into small, reusable leaves.
Run after gen26portable, before starting its native receipts. Only scheduling changes;
every eight-entry block and the full all-row certificate are retained, unchanged."""
from pathlib import Path
import os,re
base=Path(os.environ['KIWI_CERT_OVERLAY'])/'KiwiLean/S0047'
def fair():
 for q in range(64):
  f = base/f'FiniteOracle26Checked{q}.lean'
  text=f.read_text()
  pos=text.index('private theorem block')
  hdr=text[:pos]
  body=text[pos:]
  footer='end\nend KiwiLean.S0047.FiniteAtlas26.NativeChars\n'
  blocks=re.findall(r'^private theorem block(\d+) (.+?)$',body,re.M)
  assert len(blocks)>=12
  tail=body[body.index(f'theorem valid{q}'):].strip()+'\n'
  for i,t in reversed(blocks):tail=re.sub(r'\bblock'+i+r'\b',f'cert_{q}_{i}',tail)
  # The first eight nodes are a timing/safety probe. Every subsequent job ≤24.
  groups=[blocks[:1]] + [blocks[j:j+3] for j in range(1,len(blocks),3)] if q==0 else [blocks[j:j+3] for j in range(0,len(blocks),3)]
  imports=[]
  for j,group in enumerate(groups):
   mod=f'FiniteOracle26Checked{q}'+('' if j==0 else f'Seg{j}')
   s=hdr+''.join(f'theorem cert_{q}_{i} {t}\n' for i,t in group)+'\n'+footer
   p=base/(mod+'.lean')
   ptmp=p.with_suffix('.partial');ptmp.write_text(s);ptmp.replace(p)
   imports.append('import KiwiLean.S0047.'+mod)
  agg=base/f'FiniteOracle26Validated{q}.lean'
  agg.write_text(hdr.replace('import KiwiLean.S0047.FiniteOracle26Tables','\n'.join(imports))+tail)
 tgt=base/'FiniteOracle26NativeCorrect.lean'
 tgt.write_text(tgt.read_text().replace('import KiwiLean.S0047.FiniteOracle26Checked','import KiwiLean.S0047.FiniteOracle26Validated'))
if __name__=='__main__':fair()
