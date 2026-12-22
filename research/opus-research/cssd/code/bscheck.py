# Check Conjecture D on all lattice 3-polytopes of size 6,7,8 (Blanco-Santos lists, width>1).
import sys, re, os
from fractions import Fraction as Fr
from poly import facets, lattice_points
from cmu import prep, mu_batch
from proj import diff_body, chord, primitive_dirs
def parse(fn):
    txt=open(fn).read()
    blocks=re.split(r'% Polytope ID:\s*(\S+)',txt)[1:]
    for i in range(0,len(blocks),2):
        pid=blocks[i]; rows=[list(map(int,l.split())) for l in blocks[i+1].strip().split('\n') if l.strip()]
        assert len(rows)==3
        pts=list(zip(*rows)); yield pid,[tuple(p) for p in pts]
DATA=sys.argv[1] if len(sys.argv)>1 else "bs"
tot=0; worst={}; inputs=[]; meta=[]
for n in (6,7,8):
    for pid,pts in parse(os.path.join(DATA,f'Size_{n}_latticepoints.txt')):
        F,verts=facets(pts)
        allp,ip=lattice_points(verts,F)
        assert len(allp)==n, (pid,len(allp))
        if len(ip)<2: continue
        tot+=1
        cls=len(set(tuple(x%2 for x in p) for p in allp))==len(allp)
        inputs.append(prep(verts)); meta.append((pid,len(ip),cls))
mus=[]
for i in range(0,len(inputs),100):
    mus+=mu_batch(inputs[i:i+100]); print("done",len(mus),flush=True)
viol=0; mx={}
for m,(pid,k,cls) in zip(mus,meta):
    B=Fr(1)+Fr(1,k+1)
    if m>B: viol+=1; print("VIOLATION",pid,k,m)
    key=(k,cls)
    if key not in mx or m>mx[key][0]: mx[key]=(m,pid)
print("polytopes with >=2 interior points:",tot,"violations:",viol)
for key in sorted(mx): print("k=%d parity-distinct=%s"%key,"max mu",mx[key][0],mx[key][1],"bound",Fr(1)+Fr(1,key[0]+1))
