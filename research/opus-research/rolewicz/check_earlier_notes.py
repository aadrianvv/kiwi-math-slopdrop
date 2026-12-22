# floating-point check of the explicit circle/square/hexagon/octagon bodies in the two earlier notes
import numpy as np
r2,r3=2**.5,3**.5
# note 2: hull of the unit disc and three vertical sections; angles 0, 60, 105 degrees
u=lambda d:np.array([np.cos(np.radians(d)),np.sin(np.radians(d)),0.]); z=np.array([0,0,1.])
a=r2-1
th=np.radians(np.arange(0,360,.25)); disc=[np.array([np.cos(x),np.sin(x),0]) for x in th]
sec={0:[(1,1),(1,-1)],60:[(1,0),(.5,1),(.5,-1)],105:[(1,a),(1,-a),(a,1),(a,-1)]}
P=[np.array(disc)]+[np.array([s*(c*u(d)+h*z) for c,h in v for s in (1,-1)]) for d,v in sec.items()]
def edges(V2):
    from scipy.spatial import ConvexHull
    q=ConvexHull(V2).equations; return q[:,:2]/-q[:,2:]
B=[np.array([[1,0,0],[0,1,0]])]+[np.array([u(d),z]) for d in sec]
print('note2 worst projection ratio',max((edges(P[i]@B[i].T)@(P[j]@B[i].T).T).max() for i in range(4) for j in range(4) if i!=j))
# note 1: body given by inequalities, sections compared on a fine grid of directions
t=r2-1;A=2-3*r3/4
def g(X): x,y,w=X; return max(np.hypot(x,y),abs(x)+abs(w),abs(.75*y+A*w),abs(t*x+2*y/3-w/(3*t)),abs(-t*x+2*y/3-w/(3*t)))
S=[(lambda x,u:(x,u,0),lambda x,u:np.hypot(x,u)),(lambda x,u:(x,u/3,u),lambda x,u:abs(x)+abs(u)),
 (lambda x,u:(x,u,u/r3),lambda x,u:max(abs(x)+abs(u)/r3,2*abs(u)/r3)),(lambda x,u:(x,u,-t*u),lambda x,u:max(abs(x)+t*abs(u),t*abs(x)+abs(u)))]
print('note1 max |gauge difference|',max(abs(g(m(np.cos(x),np.sin(x)))-n(np.cos(x),np.sin(x))) for m,n in S for x in th))
