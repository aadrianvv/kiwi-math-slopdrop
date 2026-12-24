"""Small rational inequalities for weighted spread. Run with Python 3."""
from fractions import Fraction as Q
def root_bounds(k,l,h):
    def data(u):
        X=(k-1)/(1-u)
        Y=(k-u)*(1-k*u)/(k-1)
        Z=k*u/Y
        Yu=-(k*k+1-2*k*u)/(k-1)
        Yk=(1-2*k*u+u*u-Y)/(k-1)
        Nu=X/(1-u)+Yu+(k-Z*Yu)/Y
        Nk=1/(1-u)+Yk+(u-Z*Yk)/Y
        return Nu,Nk/(X+Y+Z-(k-1)*Nk)
    for i in range(25):
        m=(l+h)/2
        if data(m)[0]<0:l=m
        else:h=m
    assert data(l)[0]<0<data(h)[0]
    return l,h
def normal_test(k,s,l,h,sign):
    # At fixed k, enclose N and Nk using Yk = -(1-u)^2/(k-1)^2 - u
    X=lambda u:(k-1)/(1-u)
    Y=lambda u:(k-u)*(1-k*u)/(k-1)
    Z=lambda u:k*u/Y(u)
    lo=X(l)+Y(h)+Z(l)
    hi=X(h)+Y(l)+Z(h)
    yl=(1-h)**2/(k-1)**2+l
    yh=(1-l)**2/(k-1)**2+h
    dl=1/(1-l)-yh+(l+Z(l)*yl)/Y(l)
    dh=1/(1-h)-yl+(h+Z(h)*yh)/Y(h)
    assert (dl*(1+s*(k-1))>s*hi if sign>0 else dh*(1+s*(k-1))<s*lo)
for a,b,c in [(280,441,-1),(290,443,1)]:
    k=Q(a,100)
    L,H=root_bounds(k,Q(5,100),Q(6,100))
    assert Q(5,100)<L<H<Q(6,100)
    normal_test(k,Q(b,1000),L,H,c)
print("Normal brackets passed")
def compare(s,sign):
    # bracket path contact, then compare (1+s(k-1))/N against G
    a,b=Q(28,10),Q(29,10)
    for i in range(14):
        k=(a+b)/2
        l,h=root_bounds(k,Q(5,100),Q(6,100))
        try: normal_test(k,s,l,h,1)
        except AssertionError:
            normal_test(k,s,l,h,-1)
            a=k
        else:b=k
    l=root_bounds(b,Q(5,100),Q(6,100))[0]
    h=root_bounds(a,Q(5,100),Q(6,100))[1]
    yl=(a-h)*(1-b*h)/(b-1)
    yh=(b-l)*(1-a*l)/(a-1)
    lo=(a-1)/(1-l)+yl+a*l/yh
    hi=(b-1)/(1-h)+yh+b*h/yl
    r=(1+s*(a-1))/hi if sign>0 else (1+s*(b-1))/lo
    d=7*r-1-2*s
    assert d>0 and sign*(d*d-4*(8*s*s-6*s+2))>0
compare(Q(441,1000),-1)
compare(Q(443,1000),1)
print("Phase brackets passed")
