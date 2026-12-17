# Explicit high-power Waring coefficients for every fixed binary form

This is a corollary to [*Real Waring rank after multiplication by a high power*](real-waring-growth-apolar-curves.md), not a separate discovery. Let \(F(x,y)\ne0\) be a homogeneous real form of degree \(A>0\). Write its binary apolar ideal as the complete intersection \((P,Q)\) with \(d_1=\deg P\le d_2=\deg Q\), \(d_1+d_2=A+2\). The standard apolar complete-intersection theorem is reviewed in [Boij–Carlini–Geramita, Monomials as Sums of Powers: The Real Binary Case, §§2–3](https://arxiv.org/abs/1005.3050). Then the leading coefficient of \(R_{\mathbb R}(Fz^B)\) is
\[
 e_*(F)=
 \begin{cases}
 d_1,&\text{if }(P,Q)_{d_1}\text{ contains a squarefree product of real linear forms},\\
 \max(d_2,d_1+1),&\text{otherwise}.
 \end{cases}
 \tag{1}
\]
In the first case the slope is the known binary rank of \(F\) itself; the second case makes no equality assertion about that binary rank. This determines the high-power leading coefficient for every real binary \(F\), including all fixed ternary monomial exponent pairs.

In the plane the eligible curve is defined by a single reduced homogeneous \(G(u,v,w)\in(P,Q)\). Each complex component must have a Zariski-dense real set. No such equation has degree \(<d_1\). In degree \(d_1\) every candidate is binary, and its zero set is a union of lines through \(O=(0:0:1)\). Eligibility is exactly splitting into distinct real lines; repetitions break reducedness, and a nonreal line has no dense real set. Hence the first case of (1).

Suppose this degree-\(d_1\) test fails. If \(d_1<d_2\), every equation of degree \(<d_2\) is divisible by \(P\), whose repeated or nonreal factor prevents eligibility in every such degree. At degree \(d_2\) choose a real binary \(H\) of degree \(d_2-d_1-1\) coprime to \(Q\) (e.g. a power of a real linear form avoiding the finitely many roots of \(Q\), or \(1\) when the degree is zero). Then
\[
 G=Q+wHP
\]
is homogeneous of degree \(d_2\), primitive in \(\mathbb C[u,v][w]\) since \(\gcd(Q,HP)=1\), and irreducible by degree one in \(w\). It has a Zariski-dense real set via \([u:v]\mapsto[uHP:vHP:-Q]\), which is defined everywhere and nonconstant. Thus \(e_*(F)=d_2\).

If \(d_1=d_2\), degree \(d_1\) remains impossible by hypothesis. At degree \(d_1+1\) choose a real linear binary \(L\) coprime to \(P\). The same primitive degree-one argument and parametrization give an eligible irreducible \(G=LQ+wP\). Thus \(e_*(F)=d_1+1\). In particular \(F=x^a y^s\) with \(a\le s\) gives generator degrees \(a+1,s+1\); either the smaller exponent is one, or the two pure generators are not individually split. At a tied exponent \(a\ge2\), any degree-\((a+1)\) pencil member has at most two distinct real projective roots and fails; this recovers slope \(a+2\). For \(a=s=1\) the pencil contains \(u^2-v^2\), so the slope is \(2\).

If the input generators have rational coefficients, the irreducible curves in the failed degree-\(d_1\) case admit the displayed rational parametrizations and rationally dense points. The same slope follows for rational rank in that case, by the rational evaluation-span proof. We do not assert the rational slope when the degree-\(d_1\) test passes only over \(\mathbb R\). The exact exponent-pair lower and upper constants in the more specialized monomial note are stronger than merely (1).