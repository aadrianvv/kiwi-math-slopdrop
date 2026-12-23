from elliptic import *
setp(400); D=mpfr('0.7')
m=Mode(mpc(0),mpc(0),2,D,'c')
for x in ((.3,.4),(1.5,-2.),(0.2,.0),(4,3)):
    a,b=map(mpfr,x); print("ellipse, lam=0, data cos2theta:",x,"%.2e"%float(abs(m.U(a,b)-(2*(a*a-b*b)+D)/(2+D))))
