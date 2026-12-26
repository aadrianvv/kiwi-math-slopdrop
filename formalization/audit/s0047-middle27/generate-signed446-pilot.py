"""Independent 16-node real-Specht pilot for the first two original routed S27 diagrams."""
from pathlib import Path
import argparse,json,re
p=argparse.ArgumentParser();p.add_argument('--worktree',required=True,type=Path);d=p.parse_args().worktree;root=d/'KiwiLean/S0047';data=json.loads((d/'optimized-446-routes-independent.json').read_text());nodes=data['nodes'][:16];ts=data['targets'][:2];ls=[v for v in nodes if v['kind']=='direct'];m=len(ls)
def F(x):return '['+','.join(map(str,x))+']'
def b(x):return 'true' if x else 'false'
leaves={v['id']:i for i,v in enumerate(ls)};decls={};deps={'Middle27SignedCellVerifier','Middle27PacketLeafData'}
for src in root.glob('Middle27PacketLeafChecks*.lean'):
 s=src.read_text()
 for n,lemma in re.findall(r'(?ms)^theorem signedLeaf(\d+) (.*?)(?=\n\n)',s):
  i=int(n)
  if i not in range(m):continue
  decls[i]='private theorem leaf'+n+' : (physicalLeaf '+n+').Real := signedLeaf'+n
  deps.add(src.stem)
assert set(decls)==set(range(m))
def row(v):return f'⟨{F(v["source"])},{F(v["columns"])},{b(v["symmetric"])}⟩'
def cel(v):
 h=(f'.leaf {leaves[v["id"]]}' if v['kind']=='direct' else f'.join ⟨{v["left"]},{v["right"]},{F(v["actualLeftSource"])},{F(v["actualRightSource"])}⟩');return f'({row(v)},{h})'
src=''.join('import KiwiLean.S0047.'+k+'\n' for k in sorted(deps))+'''namespace KiwiLean.S0047.FiniteCore.Slim27.SignedPacket.Live27.Pilot
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
'''
src+='\n\n'.join(decls[i] for i in range(m))+'\n\n'
src+='private def pilotStore : Array Cell := #[\n'+',\n'.join(cel(v) for v in nodes)+'\n]\nprivate def T (i : ℕ) : Cell := pilotStore[i]!\n';src+=f'private theorem signed_nodes (i : ℕ) (bound : i<16) : (T i).1.Real := by\n  apply cells_sound (M:={m}) T physicalLeaf ?_ ?_ i bound\n  · intro j hj\n    interval_cases j <;> first | '+ ' | '.join(f'exact leaf{i}' for i in range(m))+'\n';src+=f'  · exact blocks_cover (W:=16) (N:=16) (B:=1) (by decide) (by decide) (validCell T physicalLeaf {m}) (by decide +kernel)\n\n'
for j,t in enumerate(ts):
 x,y=t['positiveNode'],t['negativeNode'];v=nodes[x];src+=f'theorem original_target_{j+1} : Both (finiteSource 17) (columnShape {F(v["columns"])}) := by\n  rw [←source_as_rows 17]\n  intro q\n  cases q with\n  | false => exact signed_nodes {y} (by decide)\n  | true => exact signed_nodes {x} (by decide)\n\n#print axioms original_target_{j+1}\n';
src+='end\nend KiwiLean.S0047.FiniteCore.Slim27.SignedPacket.Live27.Pilot\n';(root/'Middle27SignedPilot.lean').write_text(src);print(m,'true leaves,',len(nodes)-m,'genuine joins',ts)
