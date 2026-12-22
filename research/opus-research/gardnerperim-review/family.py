# direct test of Prop 5.1+6.1 with the full mode-4 matrix: q=1-theta t^4 exp(-(t/d)^4); prediction: det changes sign between theta<1/2 and theta>1/2, a large
from lin import *
def prof(th,d):
    def f(t):
        T=t*t; E=np.exp(-(t/d)**4); u=4*t**3/d**4; u1=12*t*t/d**4   # E'=-uE
        g=t**4*E; g1=(4*t**3-t**4*u)*E; g2=(12*t*t-4*t**3*u-t**4*u1-4*t**3*u)*E+t**4*u*u*E
        return 1-th*g,-th*g1,-th*g2
    return f
if __name__=="__main__":
    for a in (20,40,60):
        for N in ((120,160) if a<60 else (180,220)):
            o=[]
            for th in (0,.25,.5,.75,1):
                sg,sm,_=small(matrix(prof(L(th),L(.3)),a,4,N,2*N+100,16*a)); o.append("%+.3e"%(sg*float(sm)))
            print(a,N,*o,flush=True)
