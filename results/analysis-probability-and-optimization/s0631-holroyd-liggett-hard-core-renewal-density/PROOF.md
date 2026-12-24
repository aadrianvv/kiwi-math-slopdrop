# A two-dependent hard-core process above the stationary renewal optimum

Research proof draft, 17 December 2026. The proof and exact certificate were independently checked.

**Theorem.** There is a stationary, nonrenewal, \(2\)-dependent hard-core process on \(\mathbb Z\) with occupation density \(89/250=0.356\). This surpasses the maximum \(0.3552934258\ldots\) within the stationary renewal class proved in the companion [renewal optimum](holroyd-liggett-two-dependent-hard-core-renewal-optimum.md). In particular no critical law in the unrestricted problem can be a stationary renewal process. This is not an upper bound for the unrestricted maximum.

The original source is [Holroyd–Liggett, *Finitely dependent coloring*, Open Problems (iii), p. 39](https://arxiv.org/pdf/1403.2448#page=39), published in 2016. The answer to their specific \(p_2=1/3\) question was already negative in the companion stationary renewal example at \(7/20\). The distinct point here is that marks at successive occupations matter: one cannot restrict optimal constructions to renewal laws. Coefficient positivity is certified by exact rational arithmetic for a finite prefix plus a rigorous complex-analytic bound for every remaining coefficient.

## 1. Force rank-one long returns while allowing marked short returns

Use two marks at occupied times. Put
\[
 p=\frac{89}{250},\quad s=\frac12,\quad r=\frac{43}{80},\quad
 d=r^2(-r^3+r^2-sr+s-p)=\frac{8396309}{3276800000},\quad
 w=1-\frac{d}{ps}=\frac{574874091}{583270400}.
\]
Here \(p\) is initially just a parameter. Set \(\pi=(w,1-w)\), a row vector, \(J=\mathbf1\pi\), and let \(Q=\operatorname{diag}(s,0)\). Our desired matrix return generating function (rows initial mark, columns terminal mark) is
\[
 U(z)=I+Qz^2+\frac{p z^3}{1-z}J,\qquad F(z)=I-U(z)^{-1}.
\]
The matrix \(F_n=[z^n]F(z)\) is to specify the joint next-gap/next-mark distribution. Matrix inversion gives
\[
 D(z)=1-z+s z^2+(p-s)z^3+d z^5=(1-z)(1+s z^2)+p z^3[1+(1-w)s z^2],
\]
\[
 F_{11}=\frac{N(z)}{D(z)},\quad N(z)=s z^2+(pw-s)z^3+d z^5,\qquad
 F_{12}=\frac{p(1-w)z^3}{D(z)},\quad
 F_{21}=\frac{p w z^3}{D(z)},\quad
 F_{22}=\frac{p(1-w)z^3(1+s z^2)}{D(z)}.                \tag{1}
\]
For example, invert \(\operatorname{diag}(1+s z^2,1)+p z^3 J/(1-z)\) by a rank-one update, and use \(d=p(1-w)s\). Hence all that is needed for coefficient nonnegativity is that of \(D^{-1}\) and \(N D^{-1}\).

## 2. All coefficients are nonnegative

The reciprocal denominator polynomial \(\lambda^5D(1/\lambda)\) factors as \((\lambda-r)b(\lambda)\) where
\[
 b(\lambda)=\lambda^4-\frac{37}{80}\lambda^3+
 \frac{1609}{6400}\lambda^2-\frac{4541}{512000}\lambda-
 \frac{195263}{40960000}.
\]
All roots \(\lambda_i\) of \(b\) have modulus \(<1/2\), by the exact Schur test below. For completeness, for a real polynomial \(c(z)\) with leading and constant coefficients \(a,e\) satisfying \(|e|<|a|\), \(c\) has all roots in the open unit disk if and only if \((a c(z)-e z^{\deg c}c(1/z))/z\) does. On the unit circle the two unscaled polynomials have equal absolute values, so Rouché gives equality of the open-disk counts before the division by \(z\) if \(c\) has no boundary zero. For the converse a boundary zero of \(c\) would also be a boundary zero after the transform, excluded by the inductive test. Apply this to \(2^4 b(z/2)\).

Thus \(D=(1-r z)B(z)\) where \(B(z)=\prod_i(1-\lambda_i z)\), and subtracting the simple dominant polar term from \(1/D\) or \(N/D\) gives analytic remainders on \(|z|\le25/13\):
\[
 1/D= A/(1-rz)+E_1(z),\qquad
 N/D=A N(1/r)/(1-rz)+E_2(z),\quad A=1/B(1/r).
\]
Here \(1/16<A<43000\): conjugate pairs and real roots give \(B(1/r)>0\), and each factor has absolute value between \(1-(1/2)/r\) and \(1+(1/2)/r\). Further,
\[
 N(1/r)=1/r-1-p(1-w)/r^3\in(4/5,1).
\]
Indeed \(N(z)=D(z)-(1-z+p(1-w)z^3)\), \(1/r=80/43<2\), and \(p(1-w)=2d<0.006\). Hence both leading coefficients are \(>1/20\) and \(<43000\).

On \(|z|=25/13\) one has \(|1-rz|\ge7/208\), \(|B(z)|\ge26^{-4}\), and \(|N(z)|<7\) using \(|z|<2,\ 0<d<0.003,\ |pw-s|<1/2\). Therefore
\[
 \max(|E_1(z)|,|E_2(z)|)
 < 208\cdot26^4+(208/7)43000 <10^8.
\]
Cauchy's coefficient bound proves strict positivity of both coefficient sequences at every \(n\ge1000\), since \(20\cdot10^8(208/215)^{1000}<1\) exactly. Below is a complete replay verifying the finite prefix and the Schur steps. It uses only rational and integer arithmetic. Writing \(L=3276800000\), the prefix recurrence computes \(L^n[z^n]D^{-1}\) and applies the numerator shifts, so it entails no rounding.


```python
from fractions import Fraction as Q

p, s, r = Q(89,250), Q(1,2), Q(43,80)
d = r*r*(-r**3+r*r-s*r+s-p)
w = 1-d/(p*s)
assert (d,w) == (Q(8396309,3276800000),Q(574874091,583270400))
assert 0 < w < 1

a = [Q(1), -Q(1), s, p-s, Q(0), d]
b = [a[0]]
for x in a[1:]:
    b.append(x+r*b[-1])
assert b.pop() == 0
assert b == [Q(1), Q(-37,80), Q(1609,6400),
             Q(-4541,512000), Q(-195263,40960000)]
c = [x*2**i for i,x in enumerate(b)]  # 2^4 b(z/2)
while len(c) > 1:
    a0, e = c[0], c[-1]
    assert abs(e) < abs(a0)
    c = [a0*x-e*y for x,y in zip(c,c[::-1])][:-1]
assert c[0] != 0

L = 3276800000
def integer(x):
    assert x.denominator == 1
    return x.numerator

D2, D3, D5 = map(integer, (s*L**2, (p-s)*L**3, d*L**5))
N3 = integer((p*w-s)*L**3)
H = [1]
def h(n):
    return H[n] if n >= 0 else 0

for n in range(1,1000):
    H.append(L*h(n-1)-D2*h(n-2)-D3*h(n-3)-D5*h(n-5))
assert all(x > 0 for x in H)
G = [D2*h(n-2)+N3*h(n-3)+D5*h(n-5) for n in range(1000)]
assert all(x >= 0 for x in G)
assert [n for n,x in enumerate(G) if x == 0] == [0,1,5]
assert 20*10**8*208**1000 < 215**1000
```


## 3. A stationary marked countdown law of density \(p\)

All entries of \(F\) are analytic on a disk of radius \(>1\) and \(F_0=F_1=0\), so the gap-length sums and first moments exist. At \(z=1\), \(D(1)=p[1+s(1-w)]\). Formula (1) gives both row sums of \(F(1)\) equal to one, and \(wF_{12}(1)=(1-w)F_{21}(1)\) implies \(\pi F(1)=\pi\). The mean gap averaged at the embedded stationary mark law is \(\mu=\pi F'(1)\mathbf1=1/p\): multiply \((I-F(z))U(z)=I\) on the left by \(\pi\) and on the right by \(\mathbf1\), use
\[
 U(z)\mathbf1=(I+z^2 Q)\mathbf1+\frac{p z^3}{1-z}\mathbf1,
\]
and let \(z\uparrow1\). The term with \((I+z^2Q)\mathbf1\) tends to zero by stationarity of \(\pi\) for \(F(1)\); the other tends to \(p\,\pi F'(1)\mathbf1=1\).

For an explicit stationary law, state \((j,k)\) means that mark \(j\) is next and \(k\) steps remain until that occupied time. For \(k>0\) decrement \(k\); from \((i,0)\), draw a pair \((n,j)\) with probability \((F_n)_{ij}\) and move to \((j,n-1)\). The law
\[
 \bar\pi(j,k)=p\sum_i\pi_i\sum_{n>k}(F_n)_{ij},\qquad k\ge0
\]
is stationary: its total mass is \(p\mu=1\), \(\bar\pi(j,0)=p\pi_j\), and the incoming balance at \((j,k)\) is \(\bar\pi(j,k+1)+\sum_i\bar\pi(i,0)(F_{k+1})_{ij}\). Take this chain on the whole integer line. The output \(X\) is 1 precisely at states \((j,0)\), hence has density \(p\), and has no consecutive ones because no next gap has length one. This construction explicitly obtains stationarity and the occupation intensity, rather than assuming the latter from the prescribed return matrices.

## 4. Full setwise two-dependence and nonrenewal

First-step conditioning from a marked renewal gives return matrices with generating function \((I-F)^{-1}=U\). On an ordered nonempty set of occupied test sites \(i_1<\cdots<i_\ell\), the joint occupation probability is \(p\pi U_{i_2-i_1}\cdots U_{i_\ell-i_{\ell-1}}\mathbf1\). A consecutive gap of at least three splits this product into the product of the two corresponding occupation probabilities exactly, because \(U_n=p\mathbf1\pi\) for \(n\ge3\). For arbitrary finite sets at mutual distance greater than two, every component of their union formed by consecutive gaps at most two belongs to one set; the same components appear when evaluating each set separately. Thus all occupation-subset moments factor, even for interlacing sets. Inclusion–exclusion for zero bits gives independence of the complete restrictions and hence \(2\)-dependence; cylinder approximation extends this to the generated sigma fields if needed.

The conditional probability of an occupied gap-two continuation from a stationary occupied point is \(\pi Q\mathbf1=ws\). The conditional probability of two consecutive gap-two continuations is \(\pi Q^2\mathbf1=ws^2\), strictly larger than \((ws)^2\) since \(0<w<1\). (Gap two is automatically a first gap by hard-core.) Thus successive gaps are not independent. This proves the asserted nonrenewal bound, without determining the unrestricted maximum.