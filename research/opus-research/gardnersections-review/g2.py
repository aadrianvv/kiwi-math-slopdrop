# G_2 from my own solution of the model equation: second-kind equation on (0,6) by Chebyshev collocation, normalisation by the Laplace-side ODE
import sys; sys.path.insert(0,'/home/user/kiwi-math-slopdrop/research/opus-research/gardnersections')
import numpy as np, check_sign as cs
from numpy.polynomial import chebyshev as Ch
from scipy.special import hyperu
from scipy.integrate import solve_ivp
cs.setup_g(); Y=6.;n0=44; nod=Y*(1+np.cos(np.pi*(np.arange(n0)+.5)/n0))/2; V=lambda x:Ch.chebvander(2*np.asarray(x)/Y-1,n0-1)
gx,gw=np.polynomial.legendre.leggauss(60);gx=(gx+1)/2;gw=gw/2
def run(n):
    g=(n-2)/2;ka=3/(n*(n-2)); c=np.linalg.solve(V(nod),g/(1+nod)**(1+g))
    for it in range(30): # Newton for (1+w)e+e*e=g
        F=np.empty(n0);J=np.empty((n0,n0)); 
        for i,w in enumerate(nod): A=V(w*gx);B=V(w-w*gx);a=A@c; F[i]=(1+w)*(V([w])@c)[0]+w*(gw*a)@(B@c)-g; J[i]=(1+w)*V([w])[0]+2*w*(gw*a)@B
        d=np.linalg.solve(J,F);c=c-d
        if abs(d).max()<1e-13: break
    e=lambda w:V(w)@c
    M=np.empty((n0,n0))
    for i,y in enumerate(nod):
        z=np.sqrt(y)*gx; ker=e(y-z*z)*(3*z*z/g+ka)-g*ka; M[i]=(y**1.5*V([y])[0]-2*np.sqrt(y)*(gw*ker)@V(z*z))/y
    U,s,W=np.linalg.svd(M);N=W[-2:].T; T=np.array([V([0.])[0],[Ch.chebval(-1.,Ch.chebder(np.eye(n0)[j]))*2/Y if j else 0 for j in range(n0)]]); N=N@np.linalg.inv(T@N)
    z=np.sqrt(Y)*gx; qx,qw=np.polynomial.legendre.leggauss(400); z=np.sqrt(Y)*(qx+1)/2;w=np.sqrt(Y)*qw/2; H=2*(V(z*z)@N)*w[:,None]; G=cs.W(z)@H
    P=7.; h=np.exp(-P*z*z)@H; hp=-(z*z*np.exp(-P*z*z))@H
    E=lambda P:g*hyperu(g+1,1,P)/hyperu(g,0,P)
    f=lambda P,u:np.concatenate([u[2:],-(3/g)*E(P)*u[2:]+ka*E(P)*u[:2]-g*ka*u[:2]/P])
    r=solve_ivp(lambda x,u:-np.exp(-x)*f(np.exp(-x),u),(-np.log(P),25),np.concatenate([h,hp]),method='DOP853',rtol=1e-12,atol=1e-14).y[:,-1]
    I=r[:2]; M1=-(I[0]*r[3]-I[1]*r[2]); G2=(I[0]*G[1]-I[1]*G[0])/M1
    print("n=%d e(0)=%.6f e'(0)=%.5f sing.val. %.0e %.0e | I %s M1 %.6f G2=%.6f G1-type; predicted a^2 D/theta = %.4e"%(n,e(np.array([0.]))[0],(e(np.array([1e-5]))-e(np.array([0.])))[0]*1e5,s[-3],s[-2],I,M1,G2,-ka**2*M1**2*G2/16))
for n in (4,5,6,7,8): run(n)
