import sympy as s
c,t,z=s.symbols('c t z');h=1-c;H=1+c;a=(h+t)/2; b=(h-t)/2;P=c*(h*h-t*t)/4;Sa=a*(1-a)
C=s.Poly(s.expand(-6*Sa**2*(2*a-1)**2+12*P*a*(1-6*Sa)),t)
def R(n):return 2*sum(C.nth(j)*((-1)**(n-j+1)/h**(n-j)+1/H**(n-j))/(n-j) for j in range(n))
for expr,n,sub,power,den,factor,expected in [(R(6)+3*c/2,6,(1+z)/(3+z),13,3+z,6144,[15384,81768,184731,234489,187400,100944,38594,10862,2248,320,27,1]),(R(4)+3*c/2,4,(1+z)/(3+z),9,3+z,7680,[558,1908,2763,2163,950,224,25,1]),(R(4)+3*c/2-4*c*C.nth(4)/(h*H),4,(1+z)/(3+2*z),9,3+2*z,480,[6624,44496,131196,222876,240449,170883,80024,23820,4091,309])]:
 pol=s.Poly(s.cancel((480*h**n*H**n*expr).subs(c,sub)*den**power/factor),z)
 assert pol.all_coeffs()[::-1]==expected,(n,pol.all_coeffs()[::-1]); print('PASS',n,pol.degree())
print('all certificate polynomials PASS')
