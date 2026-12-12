> **ID:** `Audit 1.1` · **Category:** Result on Externally Posed Problem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2025
> **Target / Source:** [Andrews–El Bachraoui (2025), Open Problem 1 (arXiv:2507.09276)](https://arxiv.org/abs/2507.09276)
> **Verification Status:** 🟢 Lean 4 plus documented exact external replay · [exact scope and replay](../../../formalization/SCOPES.md)
> **Scope & Prior-Work Credit:** Andrews–El Bachraoui (2025, §8, p. 10) already record negative coefficients at m=5 (first at n=688); retained contribution is the uniform negative answer for all m > 4 with k=2. Positivity of C′(2,m) for m ≤ 3 is their Theorem 2, m=4 is their (open) Conjecture 2; the later positivity proof of Chern–Wang (arXiv:2601.19845) concerns C′(k,1), a different family.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/audit-1-1.md)

---

# Andrews–El Bachraoui Open Problem 1: no positive multiplicity above four

**Exact source:** [Andrews–El Bachraoui, arXiv:2507.09276, §8, Open Problem 1](https://arxiv.org/html/2507.09276v1#S8). The answer is **no**: for every integer $`m>4`$, the source series $`C'(2,m,q)`$ has a strictly negative coefficient. The argument below proves uniform negativity for $`m\ge10000`$; the accompanying exact integer replay checks every $`5\le m<10000`$. For context, the earlier Wave 58.1 draft gave only an ineffective cutoff.

## Products, partial fractions, and notation

Let $`T_u=u(u+1)/2`$ and $`G(q)=\sum_{u\ge0}q^{T_u}`$. By the source definition and Gauss's triangular identity,

```math
C'(2,m,q)=\sum_{j\ge0}q^{(2j+1)m} F_j(q),\qquad
F_j(q)=G(q)^2 R_j(q),\quad
R_j(q)=\frac{1}{1-q^2}\prod_{\ell=1}^{j}\frac{(1-q^{2\ell-1})^2}{(1-q^{2\ell})(1-q^{2\ell+2})}.
```

Write $`f_j(n)=[q^n]F_j(q)`$. The coefficient of $`q^h`$ in $`R_1`$ is $`(-1)^h P_1(h)`$ plus a function bounded in absolute value by $`5/16`$, where

```math
P_1(h)=h^2/8+3h/4+15/16.
```

Indeed,

```math
R_1=-\frac{q}{4(1+q^2)}+\frac{5}{16(1+q)}+\frac{3}{8(1+q)^2}+\frac{1}{4(1+q)^3}+\frac{1}{16(1-q)}.
```

Similarly,

```math
\begin{split}
R_2={}&-\frac{2(q+1)}{27(1-q+q^2)}-\frac{2q-3}{16(1+q^2)}
+\frac{1}{8(1+q^2)^2}+\frac{3}{128(1-q)}\\
&+\frac{769}{3456(1+q)}+\frac{119}{576(1+q)^2}+\frac{47}{288(1+q)^3}
+\frac{5}{48(1+q)^4}+\frac{1}{24(1+q)^5}.
\end{split}
```

The terms at $`-1`$ give the coefficient $`(-1)^h P_2(h)`$, with

```math
P_2(h)=h^4/576+5h^3/144+71h^2/288+35h/48+2551/3456.
```

The pole of order two at each of $`i,-i`$, from $`1/[8(1+q^2)^2]`$, gives $`(h+2)(i^{-h}+(-i)^{-h})/32`$. Coefficients of the three remaining simple-pole summands, combined, are bounded by $`4/27+3/16+3/128`$ (the series for $`1/(1-q+q^2)`$ has coefficients of absolute value at most one). For $`n\ge1`$, the number of ordered pairs of triangular numbers whose sum is at most $`n`$ is at most $`(\sqrt{2n}+1)^2\le6n`$.

## Explicit Poisson–Bessel bounds

For $`j\ge1`$ and $`|\zeta|=1`$, put

```math
U_{\zeta,j}(n)=\sum_{u,v\ge0}\zeta^{T_u+T_v}(n-T_u-T_v)_+^j,\qquad
y=n+1/4,\quad R=\sqrt{2y}.
```

A compact radial kernel gives an absolutely convergent Poisson expansion. In detail let $`K_j(x)=(R^2-|x|^2)_+^j`$ in the plane, using Fourier convention $`e^{-2\pi i x\cdot \xi}`$, and put $`\rho=|\xi|>0`$. Polar integration (integrating the power against $`rJ_0(2\pi \rho r)`$, or using the series of $`J_0`$) gives

```math
\widehat K_j(\xi)= \frac{j!}{\pi^j} R^{j+1}\rho^{-j-1}J_{j+1}(2\pi R\rho).
```

For $`2\le\nu\le5`$ and real $`z\ge150`$, [DLMF §10.17(iii)](https://dlmf.nist.gov/10.17.iii), using the Hankel expansion through order $`z^{-4}`$, gives

```math
J_\nu(z)=\sqrt{\frac{2}{\pi z}}
\big(\cos(z-\nu\pi/2-\pi/4)+E_\nu(z)\big),\quad |E_\nu(z)|<1/10.
```

In fact the absolute error inside the parentheses is at most $`\sum_{\ell=1}^6 |a_\ell(\nu)|/150^\ell<0.086`$ using DLMF 10.17.1. The first omitted even and odd terms have indices 6 and 5, respectively. Thus the Fourier series here is absolutely convergent since $`j+3/2>2`$; to apply Poisson one may Fourier expand the continuous, modulated periodization on the unit torus.

For $`\zeta=-1`$, extend $`u,v`$ to all integers (a factor $`1/4`$ in the sum), put $`x=(u+1/2,v+1/2)`$, and use $`(-1)^{T_u}=\sqrt2\cos(\pi(u+1/2)/2)`$. The polynomial weights become $`2^{-j}K_j(x)`$. Expanding the cosines yields four equal shifted Fourier sums by reflection. Poisson therefore gives

```math
U_{-1,j}(n)=2^{-j-1}\sum_{a\in\mathbb Z^2}(-1)^{a_1+a_2}\widehat K_j(a-(1/4,1/4)).
```

Write $`\rho_0=\sqrt2/4`$; the unique closest frequency is the $`a=0`$ term. For $`e=j+3/2`$, the off-minimum sum of $`\rho^{-e}`$ is bounded by

```math
M_e=8(4/3)^e(1+1/(e-2)).
```

Indeed the shell $`\max(|a_1|,|a_2|)=\ell\ge1`$ has $`8\ell`$ points and $`\rho\ge(3/4)\ell`$; bound $`\sum_{\ell\ge1}\ell^{1-e}`$ by its first term plus an integral. For all $`n\ge9500`$, the Bessel argument is above 150, and hence

```math
|U_{-1,1}(n)|\le 3y^{3/4},\quad
|U_{-1,2}(n)|\le 1.6y^{5/4},\quad
|U_{-1,3}(n)|\le 2.2y^{7/4}.
```

To see these numerical bounds, for each $`j=1,2,3`$ the prefactor is at most $`1.1\,C_j(\rho_0^{-e}+M_e)`$, where $`C_j=2^{-j-1}j!\pi^{-j-1}2^{j/2+1/4}`$; these are less than $`2.94,1.58,2.12`$ respectively using $`3.14159<\pi<3.14160`$. For $`j=4`$, $`M_{11/2}\rho_0^{11/2}<0.165`$, and $`C_4\rho_0^{-11/2}/576>0.0061`$. If $`\cos(\pi\sqrt y-11\pi/4)\ge0.99`$, the main Fourier term then dominates absolutely:

```math
U_{-1,4}(n)/576
\ \ge\ 0.0061(0.99-0.1-1.1\cdot0.165)y^{9/4}
\ >\ 0.0043 y^{9/4}.
```

For $`\zeta=i,-i`$, the periodic sequence $`\zeta^{T_u}`$ has period 8, and shifting $`u`$ by 4 changes its sign. Its finite Fourier expansion therefore uses only the four odd frequencies $`c/8`$ modulo one and each coefficient has absolute value at most one. After the same extension to half-integers and the same Poisson step, $`U_{\zeta,1}`$ is bounded in absolute value by $`1/8`$ times the sum of $`|\widehat K_1|`$ over all points with both coordinates odd multiples of $`1/8`$. The minimum length $`\sqrt2/8`$ gives Bessel argument $`(\pi/2)\sqrt y>150`$ for $`n\ge9500`$. The sum of $`\rho^{-5/2}`$ there is at most $`32\cdot34`$: divide coordinates by $`1/4`$ to get the half-integer lattice, count four points at radius $`1/\sqrt2`$, and bound the shell of maximum coordinate $`h+1/2`$ for $`h\ge1`$ by $`8h+4`$ points each of length at least $`h+1/2`$. The shell sum is at most $`8\sum_{h\ge1}h^{-3/2}\le24`$. Consequently $`|U_{\zeta,1}(n)|<30y^{3/4}`$, since $`1.1\,(32\cdot34)\,2^{3/4}/(8\pi^2)<26`$.

## Negativity for $`m\ge10000`$

Choose the largest $`b=(2z+11/4)^2-1/4\le m-1`$ with $`z`$ a nonnegative integer, and choose an odd integer $`r`$ nearest to $`b`$. Then $`r\le m`$, $`|r-b|\le1`$, and the difference between successive candidates for $`b`$ gives $`r\ge m-6-4\sqrt{m+1/4}>0.95m`$. The phase of $`r`$ differs from an integer multiple of $`2\pi`$ by at most $`\pi/(\sqrt{r+1/4}+\sqrt{b+1/4})<0.02`$, giving the cosine bound needed above. Since $`r`$ is odd, the leading term of $`f_2(r)`$ is negative. With $`y=r+1/4`$, the preceding estimates give

```math
f_2(r)\le -0.0043y^{9/4}+0.08 y^{7/4}+0.4y^{5/4}+4.1y^{3/4}+8r.
```

Here the coefficient of $`y^{3/4}`$ uses both $`35|U_{-1,1}|/48`$ and the two terms $`|U_{\pm i,1}|/32`$; the bounded simple terms and constant terms have a total coefficient bound below $`1.3`$ before summing over pairs. Also, for $`n\ge9500`$,

```math
f_1(n)\le 0.2(n+1/4)^{5/4}+2.25(n+1/4)^{3/4}+7.5n,\qquad f_0(n)\le6n.
```

At index $`5m+r<7m`$ only the first three summands contribute. Use $`0.95m<r\le m`$, $`2m+r+1/4<3.001m`$, $`r+1/4<1.001m`$. Adding the bounds gives

```math
f_0(4m+r)+f_1(2m+r)+f_2(r)
\le -0.0038m^{9/4}+0.081m^{7/4}+1.20m^{5/4}+10m^{3/4}+61m<0.
```

The last inequality follows by dividing by $`m^{9/4}`$ and checking the decreasing positive sum at $`m=10000`$.

The decimal comparisons in the analytic bounds can also be replayed with outward rational arithmetic using `python3 analytic-andrews-constants.py`.

## Exact finite bridge

Run `python3 analytic-andrews-finite.py` (add `--all` for all witnesses). It forms $`F_j`$ with exact integer arrays and independent truncated numerator and denominator updates. For each of $`5,\ldots,9999`$ it finds an actual negative coefficient, using the $`j\le2`$ formula when available and the full source sum through index 5000 for the other cases. No approximation or empirical threshold is used; those cutoffs are certified by explicit witnesses and the inequality above.

**Scope and priority:** The paper already gave a negative coefficient for $`m=5`$. Positivity for $`m\le 3`$ is the source's Theorem 2 and positivity at $`m=4`$ is the source's Conjecture 2 (not, as far as the 2026-12 search found, proved anywhere). The new claim here is the uniform negative answer for integers $`m>4`$ to Open Problem 1, not a result about the distinct $`D'`$-family.

## Prior work and what is new

*Added by the verification campaign (2026-12).*

- **Source.** Andrews–El Bachraoui, *Certain positive $`q`$-series and inequalities for two-color partitions*, arXiv:2507.09276v1 (July 2025). Equation (1.2) defines $`\sum_n C'(k,m,n)q^n=\sum_{n\ge0}q^{m(2n+1)}(q^{2n+2},q^{2n+2k};q^2)_\infty/(q^{2n+1};q^2)_\infty^2`$; §8, Remark 2 reports that $`C'(2,5,n)`$ oscillates, with first negative values at $`n=688,690,692,887,\dots`$, and asks (Open Problem 1, p. 10): *are there any positive integers $`m>4`$ for which the series $`\sum_n C'(2,m,n)q^n`$ is positive?* The answer proved here is **no**. The $`m=5`$ witness found by the bundled replay is $`n=688`$, matching the source.
- **Later literature (searched 2026-12).** Chern–Wang, arXiv:2601.19845 (Jan. 2026), prove the source's Conjecture 1 (positivity of $`C'(k,1)`$ for all $`k`$); Banerjee–Bringmann–Keith, arXiv:2601.04014, treat the same $`m=1`$ family for $`5\le k\le10`$; Shen, arXiv:2612.10649, gives combinatorial positivity results for related refinements. None of these addresses $`C'(2,m)`$ with $`m>4`$, and no resolution of Open Problem 1 was found.
- **Standard ingredients.** Gauss's triangular-number identity $`\sum_{u\ge0}q^{T_u}=(q^2;q^2)_\infty/(q;q^2)_\infty`$; the radial Fourier transform of $`(R^2-|x|^2)_+^{j}`$ in $`\mathbb R^2`$, which follows from Sonine's finite integral [DLMF 10.22.19](https://dlmf.nist.gov/10.22.E19) with $`\mu=0,\ \nu=j`$ and Poisson summation for a continuous compactly supported function with absolutely summable transform; DLMF 10.17.1, 10.17.3 and the real-argument error bounds of DLMF §10.17(iii).
- **What this writeup adds.** An effective Poisson–Bessel lower bound on $`|f_2(r)|`$ at a phase-selected odd index, giving a negative coefficient for every $`m\ge10000`$, plus an exact integer replay covering $`5\le m\le 9999`$. Together they settle Open Problem 1 negatively.

## Reproducibility

*Added by the verification campaign (2026-12).* The finite range $`5\le m\le9999`$ rests on computation (**THEOREM-CRITICAL**): `checks/analytic-andrews-finite.py --all` lists one negative coefficient per $`m`$, and `checks/analytic-andrews-finite-lean-mirror.py` recomputes each from the integer recurrence that Lean proves equal to the source coefficients (the premise `FiniteWitnessCheck` of `formalization/KiwiLean/Audit1_1Finite.lean`). `checks/analytic-andrews-constants.py` replays the decimal comparisons above in outward rational arithmetic, and `checks/analytic-andrews-source-crosscheck.py` recomputes 205 witnesses directly from the infinite-product factors (both **SANITY-ONLY** given the Lean check). From `checks/`, standard-library Python 3:

```
python3 analytic-andrews-finite-lean-mirror.py   # ~2 s; "Exact Lean recurrence replay passed at all 9995 finite multiplicities."
python3 analytic-andrews-constants.py            # <1 s; "All analytic numeric comparisons certified with outward rational bounds."
python3 analytic-andrews-source-crosscheck.py    # ~2 s; "... independently verified 205 witness coefficients through degree 1254."
python3 analytic-andrews-finite.py --all | sha256sum   # ae4c4a038978746f1fe93f4af5367a6c59acaf4bc4bb9f5f010e4f5607b2d790
```

The Lean replay and its four named premises are described in [`checks/LEAN-REPLAY.md`](checks/LEAN-REPLAY.md).
