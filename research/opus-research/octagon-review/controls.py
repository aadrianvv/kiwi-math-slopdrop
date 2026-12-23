"""Writes control polygons (scaled by 10) into the folder argv[1]; same input format as lines_modp.cpp."""
import sys, os
H=[(410,0,-100,0),(-880,1000,0,0),(600,0,-120,0),(840,0,-80,0),(1020,0,10,0),(600,0,-20,0),(470,0,150,0),(-1000,880,0,0),(110,0,230,0)]
def out(n,H):
    with open(os.path.join(sys.argv[1],n+'.txt'),'w') as f:
        print(2*len(H),file=f)
        for h in H+[tuple(-x for x in h) for h in H]: print(*h,file=f)
def pert(d): return [(h[0]+d.get(i,(0,0))[0],h[1],h[2]+d.get(i,(0,0))[1],h[3]) for i,h in enumerate(H)]
# A: 16-gon through an explicit sheared regular octagon: p_k = C_k u + S_k w, u=(7,1), w=(3,5), plus a bump between neighbours
c=[(0,1),(1,0),(0,0),(-1,0),(0,-1)]; s=[(0,0),(1,0),(0,1),(1,0),(0,0)]
p=[tuple(c[k][t]*u+s[k][t]*w for u,w in ((7,3),(1,5)) for t in (0,1)) for k in range(5)]
A=[]
for k in range(4):
    A.append(tuple(20*x for x in p[k])); A.append(tuple((13 if k%2 else 8)*(x+y) for x,y in zip(p[k],p[k+1])))
out('A_sheared',A)
# F: move only V0,V2,V6,V8 (the eight collinear points stay on the curve)
out('F1',pert({0:(1,0),2:(0,1),6:(1,1),8:(-1,1)})); out('F2',pert({0:(-1,1),2:(1,-1),6:(0,-1),8:(1,0)})); out('F3',pert({0:(3,-2),2:(-2,3),6:(-3,2),8:(2,2)}))
# S: move one vertex that destroys the collinear configuration
for i,d in ((1,(0,1)),(1,(0,-1)),(3,(1,0)),(4,(0,1)),(5,(0,-1)),(7,(0,1)),(7,(0,-1))): out('S_V%d_%+d_%+d'%(i,*d),pert({i:d}))
# T: control 1 of ../octagon/verify.py (V1 -> (100r2-89, 1)), to compare counts; it has octagons whose centre is not 0
T=list(H); T[1]=(-890,1000,10,0); out('T_verify_control1',T)
# P: 18-gon with edges of different slopes, edge k (k=0..7) passing through vertex k of the affine-regular octagon with
# centre 81*60*M(0,4) = (58320,97200) and vertices 81*60*M(C_k,S_k+4), M=((7,3),(1,5)); so it has an octagon with centre != 0
P=[(70794,0,61236,0),(80082,0,83268,0),(36558,68040,111132,9720),(130374,-22680,131436,-3240),(34302,27000,85788,33480),
   (41932,-18000,137208,-22320),(74708,-50040,57192,12600),(-87762,75060,84312,-18900),(107014,-44460,101496,-26100)]
out('P_offcentre',P)
