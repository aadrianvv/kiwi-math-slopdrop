# free-algebra check: noncommuting h,Q,y,yi, central s,k(=1/phi); P:=h(s-h), T=Q+kP; reduce y*yi=yi*y=1
from sympy import symbols, expand, Mul, Pow, Add
h,Q,y,yi=symbols('h Q y yi',commutative=False); s,k=symbols('s k')
def red(e):
    e=expand(e); out=0
    for t in Add.make_args(e):
        c,nc=t.args_cnc(); w=[]
        for f in nc:
            b,n=f.as_base_exp()
            for _ in range(int(n)):
                if w and {w[-1],b}=={y,yi}: w.pop()
                else: w.append(b)
        out+=Mul(*c)*Mul(*w)
    return expand(out)
P=h*(s-h); T=Q+k*P; c=h*T-T*h
A=[[1+T,0],[yi*c,yi*T*y]]; B=[[s-h,y],[0,yi*h*y]]
m=lambda X,Y,i,j:sum(X[i][l]*Y[l][j] for l in(0,1))
tgt=[[0,y],[yi*(P*Q-Q*P),0]]
print([[red(m(A,B,i,j)-m(B,A,i,j)-tgt[i][j]) for j in(0,1)] for i in(0,1)])
