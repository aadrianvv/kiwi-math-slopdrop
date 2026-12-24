"""Redundant low-order cross-check from the review report.
Run with assertions enabled from the directory containing COMPLETION.md.
Uses the checked definitions from checks/karlin-finite.py.
"""
from pathlib import Path
source = Path("checks/karlin-finite.py").read_text()
exec(source.split("for n in range(7,256):", 1)[0].replace("7<=n<=15","6<=n<=15"))
for n in range(4,8):
    assert 2*(n*(n-1))**n * 4*(n-1) < factorial(2*n)*2**n*(n-2)
triples.append((1108590,1410755,1515416))  # n = 6 uses index -1
def upper(n,k,r,A,s,D):
    W=frac(n-1,3*(n+1))*(4+frac(6,r-1)).upper_power(2,n)
    return big(W,frac(3,5) if n<=7 else frac(6,25))
for n in range(6,256):
    if n<=15: spline(n)
    s=[sine(pi*i/(2*n)) for i in range(n+1)]
    T=nth(factorial(n)*2**(n-1),n)
    verify(n,2,n-2,s,n*n*(n*n-1)//3,T,s[n]/s[1]*s[n-1]/s[2])
print(sorted(count.items()))
