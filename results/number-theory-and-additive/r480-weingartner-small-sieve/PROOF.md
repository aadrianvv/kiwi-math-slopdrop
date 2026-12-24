# A negative answer to Weingartner’s small-sieve Question 2

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r480.md). This is not peer review or formal verification.

Research draft, 14 December 2026. This concerns the leading constant in the **unrestricted** small sieve at unit reciprocal budget, not the earlier order-of-magnitude question or the separate lcm packing problem.

Let
\[
 H(x)=\min_{\substack{S\subseteq\{2,\dots,\lfloor x\rfloor\}\\
                       \sum_{s\in S}1/s\le1}}
       \#\{n\in\mathbb N:n\le x,\ s\nmid n\text{ for all }s\in S\}.
\]
In [*The Schinzel–Szekeres function*, arXiv:2310.13038v2, §1.3, Question 2, p. 3](https://arxiv.org/pdf/2310.13038v2#page=3) ([journal record](https://doi.org/10.1007/s40993-025-00643-9)), Andreas Weingartner asks whether
\[
 H(x)\sim c\,x/\log x,\qquad
 c=ae^{-\delta},\qquad 0.877992<c<0.878171 .
\]
The constants and their bounds are his. The answer is **no**. In fact,
\[
 \limsup_{x\to\infty}\frac{H(x)\log x}{x}
 \ \le\ \sqrt{2c}-\tfrac12\ <\ 0.826 .
\]
No matching lower bound is claimed.

## Proof

Use Weingartner’s notation. Write \(F(1)=1\) and \(F(n)=\max_{d\mid n,\,d>1}dP^-(d)\), where \(P^-(d)\) is the least prime factor. Put
\[
 \mathcal A(y)=\{n\ge1:F(n)\le y\},\qquad
 \mathcal B(y)=\{n\le y:F(n)>y,\ F(d)\le y\text{ for every proper divisor }d\mid n\}.
\]
[Weingartner, Theorems 1 and 2, pp. 1–2](https://arxiv.org/pdf/2310.13038v2#page=1), give
\[
 |\mathcal A(y)|=(a+o(1))y/\log y,\qquad
 \sum_{n\in\mathcal B(y)}1/n=1-\delta/\log y+O((\log y)^{-3/2}),
\]
with \(a=1.53796\ldots\) and \(0.560374<\delta<0.560579\).

Fix \(0<\tau<1/2<z<1\) and put \(y=\tau x\). Start with the Ruzsa–Weingartner set
\[
 S_0=\mathcal B(y)\cup\{p:y<p\le x,\ p\text{ prime}\}.
\]
Exactly \(\mathcal A(y)\) survives up to \(x\), as noted in Weingartner’s §1.3. Indeed \(F\) is monotone for divisibility and \(F(n)\ge n\). If \(F(n)>y\), take a divisibility-minimal divisor \(b\mid n\) with \(F(b)>y\). Either \(b\le y\) and \(b\in\mathcal B(y)\), or \(b>y\). In the latter case \(b\) must be prime: if composite, \(b/P^-(b)>1\) is a proper divisor with
\(F(b/P^-(b))\ge (b/P^-(b))P^-(b/P^-(b))\ge b>y\), impossible.

Now delete from \(S_0\) **all primes \(x/2<p\le zx\)**, obtaining \(S\). Each deleted prime has only itself as a positive multiple up to \(x\), and no other member of \(S_0\) divides it. Hence even under simultaneous deletion the newly exposed integers are precisely the deleted primes. By the prime number theorem,
\[
 \#\{\text{survivors}\}
 =|\mathcal A(y)|+\pi(zx)-\pi(x/2)
 =(a\tau+z-\tfrac12+o(1))\,x/\log x .
\]
For fixed \(0<u<v\), partial summation gives
\(\sum_{ux<p\le vx}p^{-1}=(\log(v/u)+o(1))/\log x\).
Therefore
\[
 \sum_{s\in S}1/s
 =1+\frac{-\delta-\log\tau-\log(2z)+o(1)}{\log x}.
\]
The coefficient of \(1/\log x\) is strictly negative if \(2z\tau>e^{-\delta}\), so this is an admissible sieve for every sufficiently large \(x\) at such **fixed** parameters.

Choose \(z=\sqrt{c/2}\) and \(\tau_0=e^{-\delta}/(2z)=z/a\); the bounds above give \(1/2<z<1\) and \(0<\tau_0<1/2\). For each fixed \(0<\epsilon<1/2-\tau_0\) use \(\tau=\tau_0+\epsilon\). First let \(x\to\infty\) to obtain a limsup bound \(2z-1/2+a\epsilon\), then let \(\epsilon\downarrow0\). This yields the claimed coefficient. The sign of the cost error at \(\tau=\tau_0\) is immaterial.

The construction does not contradict Weingartner’s Theorem 4 for his restricted family \(H^*(x)\): that family includes every prime in \((\tau x,x]\), while the improvement deliberately omits some of them.
