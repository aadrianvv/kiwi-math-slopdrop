"""Independent high-precision Bellman quadratures and analytic asymptotic checks."""
import mpmath as mp
mp.mp.dps=55
def limits(p,y):
    # This is the normalized variable u in the limiting integral.
    if p==0:return mp.mpf(0),y
    r=mp.sqrt(y*y-4*p)
    return (y-r)/2,(y+r)/2
def limit_eq(p,y):
    a,b=limits(p,y)
    return mp.quad(lambda u:y-u-(p/u if p else 0),[a,b])-1
def gen(p):
    p=mp.mpf(p);a=2*mp.sqrt(p)
    d=mp.findroot(lambda x:limit_eq(p,x),(a+mp.mpf('0.2'),a+2))
    E=(d*d-p)/3; C=(d*d-4*p)/24
    return d,E,C
def finite_eq(p,t,y):
    # Actual finite positive-support interval and original continuation cost.
    T=t*t; z=T+y*t; u=z+p-T
    r=mp.sqrt(u*u-4*z*p)
    a=2*p/(u+r) if p else mp.mpf(0)
    b=(u+r)/(2*z)
    return mp.quad(lambda x:y*t-(p/x if p else 0)-T*x/(1-x),[a,b])-1

if __name__=='__main__':
    count=0
    for p in (0,1,2,5,11,25):
        d,E,C=gen(p);prev=None
        for t in (64,128,256,512,1024,32768,1048576):
            tt=mp.mpf(t)
            q=mp.findroot(lambda y:finite_eq(p,tt,y),(d,d+2*E/tt))
            # Verify O(t^-2) normalized residual of the claimed two-term expansion.
            err=abs(q-d-E/tt)*tt**2
            assert err<500 and (prev is None or abs(q-d-E/tt)<prev)
            drift=(mp.sqrt(tt*tt+q*tt)-tt-d/2)*tt
            assert abs(drift-C)<100/tt
            prev=abs(q-d-E/tt);count+=1
    d,E,C=gen(1)
    x=mp.findroot(lambda x:(1/x-x)/2+mp.log(x)-1,(mp.mpf('0.16'),mp.mpf('0.21')))
    var=(1+x)*(1-mp.log(x))/(8*(1-x))
    assert abs(var-d*d/16)<mp.mpf('1e-49')
    print(count,'independent finite Bellman integrals')
    print('x*',mp.nstr(x,25),'constant',mp.nstr(var,25),'log coefficient',mp.nstr(C,25))
