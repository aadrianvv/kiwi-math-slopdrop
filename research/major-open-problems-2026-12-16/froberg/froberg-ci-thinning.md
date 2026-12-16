# Independent CI thinning: reducing the common degree requirement

Use the definitions, criterion, and verified A, B, C ranks of froberg-ci.md, froberg-ci-a1201.md and froberg-ci-bc.md; the final Hilbert-series step uses froberg-ci-mixed.md. No new large fixtures are needed. This refinement gives the same eventual theorem at the following sufficient cutoffs:

* Equal degrees d≥1,900,000.
* Mixed degrees m=min_i d_i≥2,700,000 and M=max_i d_i≤1.00001m.

The earlier 2·10⁹ proof is independent of this auxiliary refinement.

Set e=21⌊(m−44)/42⌋, D=2e, r=m−D, so 44≤r≤85. We will prove A at t≥113D/42−4+Σ_i(d_i−D), B at t≤70D/26−1 and C at the required mixed source. Crucially e does not need to be simultaneously divisible by 13, 23 and 4. As always, different specializations may be used for the independent open tests.

## Auxiliary four-variable restriction

Take q=⌊e/4⌋ and D₀=8q. The four-variable (8,4) restriction fixture was chosen with every monomial of all six forms having maximum exponent ≥5. Thus under the q-th power substitution these forms lie in (x₁ᵉ,…,x₄ᵉ), since 5q≥e. They are of degree D₀≤D with D−D₀≤6. The scaled baseline surjectivity and injectivity hold for generic six conditioned forms at degrees ≥21D₀/8−3 and ≤14D₀/8−1 respectively. For arbitrary six degrees between D and M the restriction argument of froberg-ci.md therefore gives

    onto in degrees ≥21D₀/8−3+6(M−D₀),      injective in degrees ≤14D₀/8−1.

Indeed 2M−1≤21D₀/8−3, so the three-variable lifting applies throughout. Also 21D₀/8−3+6(M−D₀)≤113D/42−4 and 70D/26−1−D≤14D₀/8−1 by D≥m−85, D₀≥D−6 and M≤1.00001m. Thus the original A fixture scales with D/42, and raising its seven degrees one at a time gives the claimed A threshold. The same injectivity estimate permits later individual raises in B.

## B: shrinking pure powers

Let E=13⌈e/13⌉, δ=E−e∈[0,12], D′=2E≤m. In five variables use I′=(x₁ᴱ,…,x₄ᴱ)⊂I=(x₁ᵉ,…,x₄ᵉ). At fixed I′ generic seven forms F_i of degree D′ in I′ satisfy B for I′ through 70E/13−1 by the B rank certificate, downward persistence and scaling. The B fixture and the second-boundary cycle witness both have pure-power generators, so these generic properties do hold with I′ fixed. We need one more open property for such F: modulo each of x₁,…,x₄, every six of them are free of relations through total degree 44E/13−1.

For this property use the small restriction check below in four variables: six degree-26 forms in (x₁¹³,x₂¹³,x₃¹³) have injective multiplication at total degree 43. It persists downward by multiplying a putative syzygy by a monomial. Scaling with E/13 gives the stated bound. Restricting a generic member of I′ to any of the four coordinate hyperplanes gives precisely a generic member of the ideal of the other three powers, so all required open properties hold simultaneously with the older B condition.

Write L=∏_{i=1}⁴x_i^δ. If b is a syzygy of F in total degree t≤70D/26−1 whose coefficients lie in I, then Lb has coefficients in I′, and

    t+4δ ≤ 70E/13−1.

Hence Lb=∂₂w by the old B condition. Reduce modulo any one variable x_i dividing L. Each component of ∂₂w is a relation among the other six restricted forms in degree t+4δ−D′≤44E/13−1. Thus every incident skew coefficient is divisible by x_i, i.e. x_i divides all of w. Divide the identity and repeat for all factors of L; the degree requirement only improves. We obtain b=∂₂(w/L). This proves B at the degree D′ with the smaller ideal I. By openness we may return to generic degree-e generators and generic conditioned forms before raising the seven degrees from D′ to d_i. The earlier auxiliary estimate makes these raises legitimate without further loss.

## C: thinning a split grid

Independently set E=23⌈e/23⌉, so 2E≤m. Use I′=(G′_1,…,G′_4), G′_i=x_i^E−x₅^E, Q′=S/I′. The explicit C fixture and power substitution with E/23 provide a matrix B′ of degree E with injection on (Q′_s)⁷ for every s≤2E−1. This holds in characteristic zero at these fixed generators: the pure-grid monomial basis and multiplication are integral, so the nonzero binary minors lift; downward persistence uses x₅ as a nonzerodivisor.

Over a splitting field choose any degree-e subproduct G_i of the E linear factors of G′_i and put I=(G_1,…,G_4), Q=S/I, L=∏_i(G′_i/G_i). Multiplication by L embeds Q in Q′ with degree shift 4(E−e). Indeed (I′:L)=I by removing each factor in succession: when the generator G_i H_i is shortened to G_i, H_i is monic in x_i and hence a nonzerodivisor modulo the other three generators, which do not involve x_i. Also Q is free over k[x₅] by these monic equations.

For the new B matrix take column i equal to x₅^{d_i−e−E} B′_i. Given a kernel vector y_i∈Q_{4e−5−d_i}, first cancel the common row factor x₅^{m−e−E} using regularity on Q. Then (x₅^{d_i−m}y_i)_i is a kernel vector for B′ over Q. Multiplying by L embeds this vector into the old kernel at source degree

    4e−5−m+4(E−e)=4E−5−m ≤ 2E−5.

It must vanish, hence y=0. This verifies C and explains why one may not forget to cancel the common row factor before embedding.

## Cutoffs

Put α=2.690675 and β=2.6907. From froberg-ci-mixed.md, αm−2.5<T≤βM−1.5. Write ε=0 in the equal case and ε=10⁻⁵ otherwise. The two needed inequalities are

    (α−113/42−6ε)m + 0.5 ≥ (7−113/42)r,
    (70/26−β(1+ε))m + 0.5 ≥ (70/26)r.

The first left-minus-right margin at r=85 is 167/14 for equal degrees at m=1,900,000, and 377/42 for mixed degrees at m=2,700,000. The second margin exceeds 2700 in either case; both margins increase with m. Thus the interval includes T−1 and T. The mixed field criterion, pair-boundary injection and Hilbert-function argument conclude unchanged.

## Exact four-variable restriction for B

Take the first three forms to be the pure powers x₁²⁶,x₂²⁶,x₃²⁶; modulo them take the remaining three forms with the seed below. The first three have no relations in degree 43<52, and the following check gives independent columns for the other three modulo the first three (11760 rows, 3420 columns, rank 3420; supports 830,815,838). This uses ordinary binary elimination. The reduction is valid since every multiplier in degree 17 has all exponents <26.

```python
def mons(t):
    for a in range(t+1):
        for b in range(t-a+1):
            for c in range(t-a-b+1):
                yield a,b,c,t-a-b-c
def restriction(e,t):
    d=2*e
    pack=lambda u: u[0]+64*u[1]+4096*u[2]
    s=63841
    F=[]
    J=[u for u in mons(d) if e<=max(u[:3])<d]
    for i in range(3):
        L=[]
        for u in J:
            s=(1664525*s+1013904223)%(1<<32)
            if s>=1<<31:
                L.append(pack(u))
        F.append(L)
    R={pack(u):i for i,u in enumerate(v for v in mons(t) if max(v[:3])<d)}
    n=0
    H={}
    for L in F:
        for v in mons(t-d):
            m=pack(v)
            w=0
            n+=1
            for x in L:
                if x+m in R:
                    w^=1<<R[x+m]
            while w:
                j=w.bit_length()-1
                if j not in H:
                    H[j]=w
                    break
                w^=H[j]
    print(e,t,len(R),n,len(H),list(map(len,F)))
    assert n==len(H)
restriction(13,43)
```

The numerical critical-window argument in froberg-ci-mixed.md, stated there for a larger eventual cutoff, is valid throughout the cutoffs here: the upper-end error is bounded by 250/m²+135/(16m⁴)<0.0007 after dividing by m⁴ for m≥1000. The lower-end positivity uses only Q<0 and P>0 on [2,α]; below 2m the ratio binom(t+4,4)/binom(t−m+4,4) is ≥((2m+3)/(m+3))⁴>7 for m≥1000 when t≥m. The Pascal and cycle tests also apply at these sizes.

Independent reconstruction of the new binary restriction test also gives 11,760 rows, 3,420 columns, rank 3,420 and supports of sizes 830, 815 and 838.
