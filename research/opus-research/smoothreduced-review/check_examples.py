# Floating-point illustration only (H^2, hyperboloid model, polygons; grid minimum over supporting lines).
import numpy as np
J=np.diag([1,1,-1.]);ip=lambda a,b:a@J@b
def pt(r,t):return np.array([np.sinh(r)*np.cos(t),np.sinh(r)*np.sin(t),np.cosh(r)])
def line(a,b):
    n=J@np.cross(a,b);return n/np.sqrt(ip(n,n))
def dist(a,b):return np.arccosh(max(1,-ip(a,b)))
def perp(p,q): # unit normal at p pointing to q
    v=q+ip(p,q)*p;return v/np.sqrt(ip(v,v))
def hull(P): # Klein model hull, ccw
    K=[x/x[2] for x in P];K=sorted(K,key=lambda x:(x[0],x[1]))
    def half(K):
        L=[]
        for x in K:
            while len(L)>1 and (L[-1][0]-L[-2][0])*(x[1]-L[-2][1])-(L[-1][1]-L[-2][1])*(x[0]-L[-2][0])<=1e-14:L.pop()
            L.append(x)
        return L
    A=half(K);B=half(K[::-1]);H=A[:-1]+B[:-1]
    return [x/np.sqrt(-ip(x,x)) for x in H]
def minwidth(P,N=1500):
    # supporting lines through each vertex between adjacent edge normals
    P=hull(P);best=(9,None,None);m=len(P);M=np.array(P)
    c=M.sum(0);c/=np.sqrt(-ip(c,c))
    for i in range(m):
        a,p,b=P[i-1],P[i],P[(i+1)%m]
        n1=line(a,p);n1*=np.sign(ip(n1,c));n2=line(p,b);n2*=np.sign(ip(n2,c))
        s=np.linspace(0,1,N)
        # geometric rather than uniform spacing near the ends
        Nn=np.outer(1-s,n1)+np.outer(s,n2);Nn/=np.sqrt(np.einsum('ij,jk,ik->i',Nn,J,Nn))[:,None]
        W=np.arcsinh((Nn@J@M.T).max(1));k=W.argmin()
        if W[k]<best[0]-1e-12:best=(W[k],p,Nn[k])
    return best
def cut(P,p,q,e):
    v=perp(p,q);pe=np.cosh(e)*p+np.sinh(e)*v;n=perp(pe,q);P=hull(P);out=[]
    for i in range(len(P)):
        a,b=P[i-1],P[i];x,y=ip(a,n),ip(b,n)
        if x*y<0:
            z=a*abs(y)+b*abs(x);out.append(z/np.sqrt(-ip(z,z)))
        if y>=0:out.append(b)
    return out
def report(name,P):
    i,j=max(((i,j) for i in range(len(P)) for j in range(i)),key=lambda t:dist(P[t[0]],P[t[1]]))
    p,q=P[i],P[j];w,_,n=minwidth(P)
    print(name,'Delta %.6f diam %.6f'%(w,dist(p,q)))
    for e in(.1,.01,.001):
        w2,s,n=minwidth(cut(P,p,q,e));dp=np.arcsinh(ip(p,n))
        # F3: normal of J' at p (gradient of the distance to H) versus normal of J
        g=-(n+ip(p,n)*p);g/=np.sqrt(ip(g,g))
        print('  cut %.3f Delta(Z) %.6f  signed dist(p,H_n) %.6f  angle(J\',J) %.3f deg'%(e,w2,dp,np.degrees(np.arccos(np.clip(ip(g,perp(p,q)),-1,1)))))
report('regular triangle',[pt(1,2*np.pi*k/3) for k in range(3)])
a=.4
for b in(1.0,np.arccosh(2*np.cosh(a)),1.8):
    report('rhombus a=.4 b=%.3f (2cosh a/cosh b=%.3f)'%(b,2*np.cosh(a)/np.cosh(b)),[pt(a,0),pt(b,np.pi/2),pt(a,np.pi),pt(b,-np.pi/2)])
    print('   asinh(sinh a cosh b)=%.6f, 2a=%.3f'%(np.arcsinh(np.sinh(a)*np.cosh(b)),2*a))
r=1.;report('quarter disc r=1 (80-gon arc)',[pt(0,0)]+[pt(r,t) for t in np.linspace(0,np.pi/2,81)])
