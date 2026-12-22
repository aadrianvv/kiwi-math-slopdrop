"""Independent tests, part 1: kappa under rotation, and the explicit isotropic family. Floating point, exploratory."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
import sympy as sp

print("== 1. kappa for rotated matrices, by shooting on phi''+Q0(M,phi').(M,phi')=0 itself (not on the phase ODE)")
def Q0(A,t):
    er=np.array([np.cos(t),np.sin(t)]); et=np.array([-np.sin(t),np.cos(t)]); O=np.column_stack([-er,et]); return O.T@A@O
def kappa(A):
    # q=1/phi' is regular where phi'=+-inf:  q' = q^2 Q(M,1/q).(M,1/q) = Qss M^2 q^2 + 2 Qst M q + Qtt ; q(0)=0.
    # From theta=0 integrate q up to the point where phi'=M (q=1/M), then phi' down to -M, then q again; blow-down angle must be pi.
    def end(M):
        f=lambda t,q:[(lambda Q:Q[0,0]*M*M*q[0]**2+2*Q[0,1]*M*q[0]+Q[1,1])(Q0(A,t))]
        g=lambda t,p:[-(lambda Q:Q[0,0]*M*M+2*Q[0,1]*M*p[0]+Q[1,1]*p[0]**2)(Q0(A,t))]
        kw=dict(rtol=1e-11,atol=1e-13)
        e1=lambda t,q:q[0]-1/M; e1.terminal=True
        a=solve_ivp(f,(0,50),[0.],events=e1,**kw); t1=a.t[-1]
        e2=lambda t,p:p[0]+M; e2.terminal=True
        b=solve_ivp(g,(t1,t1+50),[M],events=e2,**kw); t2=b.t[-1]
        e3=lambda t,q:q[0]; e3.terminal=True
        c=solve_ivp(f,(t2,t2+50),[-1/M],events=e3,**kw); return c.t[-1]
    return brentq(lambda M:end(M)-np.pi,0.02,20,xtol=1e-11)
for l1,l2 in [(1,1),(1,4),(0.3,7)]:
    ex=brentq(lambda k:(1+k*l1)*(1+k*l2)-4,1e-6,50)
    out=[]
    for w in [0,.3,np.pi/4,1.1,np.pi/2]:
        R=np.array([[np.cos(w),-np.sin(w)],[np.sin(w),np.cos(w)]]); out.append(kappa(R@np.diag([l1,l2])@R.T))
    print((l1,l2),"formula",round(ex,9),"shooting, 5 orientations",np.round(out,9))
# contrast: a formula using diagonal entries in the boundary frame would vary
A=np.array([[2.5,1.5],[1.5,2.5]]); print(" eigenvalues 1,4 at 45 deg; root of (1+k A11)(1+k A22)=4 would be",brentq(lambda k:(1+k*2.5)**2-4,0,5))

print("== 2. identities rechecked symbolically")
X,Y,h,g,b,c2,q11,s,t,a,c=sp.symbols('X Y h gamma b c2 q11 s theta a c',positive=True)
W=sp.Function('W')(X,Y); Q=sp.Matrix([[q11,c2*b],[c2*b,b]])
R=lambda f:sp.diff(f,X,2)+sp.diff(f,Y,2)+(Q*sp.Matrix([f.diff(X),f.diff(Y)])).dot(sp.Matrix([f.diff(X),f.diff(Y)]))
G=sp.Matrix([W.diff(X),W.diff(Y)])
rhs=(W.diff(X,2)+W.diff(Y,2)+2/(Y-h)*(W.diff(Y)+c2*W.diff(X)))/(g*W)+((Q*G).dot(G)/g-G.dot(G))/(g*W**2)
print("(4.1):",sp.simplify(sp.expand(R(sp.log(Y-h)/b+sp.log(W)/g)-rhs))==0)
f=Y**sp.Rational(-1,2); print("L0 Y^-1/2 = -1/4 Y^-5/2:",sp.simplify(f.diff(Y,2)+2/Y*f.diff(Y)+f**5/4)==0)
u=sp.log(1+a*sp.exp(s)*sp.sin(t))/c
print("explicit family solves:",sp.simplify(u.diff(s,2)+u.diff(t,2)+c*(u.diff(s)**2+u.diff(t)**2))==0)

print("== 3. explicit family u=log(1+a e^s sin t)/c against each estimate")
cc=1.7; S=np.linspace(0,30,601); T=np.concatenate([np.logspace(-16,-1,400),np.linspace(.1,np.pi/2,200)])
for a_ in [1e-6,1e-2,1.,1e3]:
    s_,t_=np.meshgrid(S,T,indexing='ij'); e=a_*np.exp(s_)
    u=np.log1p(e*np.sin(t_))/cc; us=e*np.sin(t_)/(1+e*np.sin(t_))/cc; ut=e*np.cos(t_)/(1+e*np.sin(t_))/cc
    g=np.log1p(a_*np.exp(S))/cc
    print(f"a={a_:g}: sup theta|grad u|={np.max(t_*np.hypot(us,ut)):.3f} (3.3); max(H-g)={np.max(u.max(1)-g):.1e} (6.1);",
          "u_s/u_theta<=eps: sup_{t<.01}",f"{np.max((us/ut)[:, T<.01]):.4f};",
          "min u_theta over t<.01 at s=10,20,30:",[f"{ut[int(k*20)][T<.01].min():.3g}" for k in(10,20,30)],"(6.6)")
    lo=(u-(g[:,None]+np.log(t_)/cc)).min(); hi=(u-np.maximum(g[:,None]+np.log(t_)/cc,0)).max()
    print("    Lemma 4(B): inf(u-N-l(Y))=%.3f, sup(u-[N+l(Y)]^+)=%.3f; error of NON-tangential profile at theta=e^-s/a: "%(lo,hi)+
          "%.3f (constant, not o(1))"%(np.log(2)/cc))
print("two members a1<a2: difference sup at s vs middle value (Lemma 7), and 1/c log ratio")
for s0 in (2,6,12,20):
    d=(np.log1p(3*np.exp(s0)*np.sin(T))-np.log1p(np.exp(s0)*np.sin(T)))/cc
    print("  s=%d max=%.6f middle=%.6f limit=%.6f; layer value at theta=e^-s: %.6f"%(s0,d.max(),d[-1],np.log(3)/cc,np.log(2)/cc))
