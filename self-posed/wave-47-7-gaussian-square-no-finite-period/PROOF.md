> **ID:** `Wave 47.7` · **Category:** Self-Posed Follow-Up
> **Field:** Discrete geometry and tilings · **Source Year:** —
> **Target / Source:** [Self-posed research target](https://mathoverflow.net/q/165884)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check-gaussian-square-slices.py`](checks/check-gaussian-square-slices.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** All odd-denominator axis squares only (norms are 1 or 2 modulo each relevant prime; earlier denominator-2 triangle disproof PR #30498 credited).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# No finite-period Gaussian Ehrhart rule for odd-denominator squares

For odd $`N\ge3`$ let $`P_N=[0,1/N]^2`$. Even on primitive $`(u,v)`$ such that $`u+iv`$ is Gaussian-coprime to any prescribed nonzero $`D`$, the lattice count in $`(u+iv)P_N`$ is not a polynomial on each residue pair modulo any fixed integer $`M`$. This strengthens the original modulus-$`N`$ linear-correction formulation of [Speyer, MathOverflow 165884 (2014)](https://mathoverflow.net/questions/165884/is-there-an-ehrhart-polynomial-for-gaussian-integers), already refuted by Gh0stBlock and registered with credit by CubeJerry in [PR 30498](https://github.com/lefttosolve2/open-math-agents/pull/30498). The [public formal target](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/mo-165884.lean) includes both coprimality hypotheses. Do not count the original refutation as new.

## Explicit slice asymptotic

For fixed positive $`v,N`$ take $`u`$ to infinity in a fixed residue class modulo $`N`$. Put $`A=u/N,B=v/N,r=\{A\},s=\{B\}`$. The square has vertices $`(0,0),(A,B),(A-B,A+B),(-B,A)`$. Row $`j`$ contributes $`\lfloor x_R\rfloor+\lfloor-x_L\rfloor+1`$, with $`x_L=-Bj/A`$ for $`j\le A`$ and $`x_R=A-(B/A)(j-B)`$ for $`j\ge B`$. The remaining endpoints come from the other two sides.

The row widths differ by at most $`B^2/A`$ from $`A\tau(j)`$ where $`\tau`$ is a trapezoid, rising linearly on $`[0,B]`$, equal to one on $`[B,A]`$, falling on $`[A,A+B]`$. This is $`1/B`$ times the convolution of the two interval indicators for $`[0,A]`$ and $`[0,B]`$, so

```math
\sum_{j\in\mathbb Z}\tau(j)=\frac1B\int_0^B\#(\mathbb Z\cap[t,t+A])\,dt
=A+\frac{(s+r-1)_+-rs}{B}.
```

The integrand minus $`A`$ is almost everywhere $`\mathbf{1}_{\{t\}>1-r}-r`$, with zero integral over a full period.

In the middle rows the count minus the width is $`1-\{r-Bj/A+B^2/A\}-\{Bj/A\}`$. Omitting $`B^2/A`$ costs $`O_{v,N}(1)`$ in total: at most $`B^2/A`$ per row unless the argument crosses one of finitely many jumps, and each jump changes only boundedly many rows. Extend to the full $`0\le j/A\le1`$ at bounded total rounding error. The Riemann sum differs from $`A`$ times its integral by bounded variation. With $`J=\lfloor B\rfloor`$ the two integrals of fractional parts are respectively $`(J/2+rs-s^2/2+(s-r)_+)/B`$ and $`(J/2+s^2/2)/B`$. Thus

```math
\#((u+iv)P_N\cap\mathbb Z[i])=
\frac{u^2+v^2}{N^2}
+\frac{u}{v}\big[s(1-2r)+(s+r-1)_+-(s-r)_+\big]+O_{v,N}(1).
```

Replacing $`A^2`$ by $`A^2+B^2`$ changes only a bounded term. The row formulas were compared against direct point counts for 2,915 pairs.

## Refutation on a fixed residue class

Enlarge the putative modulus to a multiple of $`N`$ and the rational primes dividing $`\mathrm{Norm}(D)`$ (note that the resulting norms are $`1`$ or $`2`$ **modulo** each relevant prime). Fix $`v`$ to be 1 modulo this modulus, and the residue of $`u`$ to be 1 modulo $`N`$ and 0 modulo the primes dividing $`\mathrm{Norm}(D)`$ but not $`N`$. Choose any residue lifting these requirements, possible by CRT. For each positive $`v`$ in its fixed residue, one may impose $`u\equiv1\bmod v`$ (the modulus is coprime to $`v`$), retaining infinitely many $`u`$. This ensures primitivity. At every rational prime dividing $`\mathrm{Norm}(D)`$ the norm $`u^2+v^2`$ is 1, or 2 if the prime divides the odd $`N`$; hence the Gaussian coprimality follows even from relatively prime ordinary norms.

With $`r=s=1/N`$ the coefficient of $`u`$ after subtracting the area term is $`(1-2/N)/(Nv)`$. For every fixed $`v`$ in the progression, the purported polynomial minus the area grows linearly along the allowed $`u`$ and must have this coefficient. Its coefficient is itself a polynomial in $`v`$, which cannot be a nonzero constant divided by $`v`$ on infinitely many values. This proves impossibility for every modulus and every polynomial degree.

## Provenance

The credited PR explicitly goes beyond the original statement's period as well: for the denominator-two right triangle, an affine correction fails for any period. We therefore do not claim new priority on generic failure of arbitrary-period affine corrections. The present theorem treats an entirely different class (every odd-denominator axis square) and rules out any polynomial degree, not only affine correction. The actual row asymptotic is constructive and independent of that earlier triangle witness. Compare also their [original proof](https://github.com/Gh0stBlock/open-math-agents/blob/b5f5cfe1de1420da9586fbdc363a1af59661b86b/proofs/mo-165884.lean). Internal target dedup gave zero hits.
