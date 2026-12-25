> **ID:** `Wave 60.4` · **Category:** Result on Externally Posed Problem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2012
> **Target / Source:** [OEIS A182418](https://oeis.org/A182418)
> **Verification Status:** ✅ `wave60_4_ranked_closure` proves the complete ranked statement: divisor-six divergence, the exact parity criterion and odd zero-orbit formula, and every periodic/unbounded seed classification for even divisors. The all-start dyadic classification, dyadic paths, and fixed-point parametrization and count are also verified. [Full Lean scope and strict three-module replay](../../../formalization/WAVE60-4-SCOPE.md), with 12 allowed-axiom reports.
> **Scope & Prior-Work Credit:** OEIS A182418 records problem and data; retained scope is the exact orbit classification.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-60-4.md)

---

# The XOR-quotient orbit diverges exactly for even divisors

**Source:** Ratushnyak, [OEIS A182418](https://oeis.org/A182418) (2012), asks whether the orbit from zero for $`F_6(x)=1+(x\mathbin{\mathrm{xor}}\lfloor x/6\rfloor)`$ tends to infinity. **Yes.** For every positive integer divisor $`d`$, the zero orbit of

```math
F_d(x)=1+T_d(x),\qquad T_d(x)=x\mathbin{\mathrm{xor}}\lfloor x/d\rfloor
```

diverges iff $`d`$ is even. For even $`d`$ it is the unique unbounded forward orbit up to tails; all other starting values are periodic from the start. In every dyadic block its segment is the unique path from the minimum of the block to the next power of two. For odd $`d`$ the orbit is $`0,1,\ldots,d,d,d,\ldots`$.

## Triangular binary inversion

If $`d=2e`$, then

```math
\left\lfloor \frac{\lfloor x/d\rfloor}{2^k} \right\rfloor
=
\left\lfloor \frac{\lfloor x/2^{k+1}\rfloor}{e} \right\rfloor .
```

The right-hand side depends only on bits strictly above position $`k`$. Hence if $`x,y`$ first differ (reading from most significant to least significant) in position $`k`$, their quotients have identical bits at position $`k`$ and higher, and $`T_d(x),T_d(y)`$ still differ there. The same identity is a descending-bit inverse algorithm.

For $`d\ge 2`$, the quotient has no bit at the highest position of $`x>0`$. Thus $`T_d`$ preserves the highest set-bit position; for even $`d`$ injectivity makes it a permutation within every dyadic block, and it fixes $`0`$. Consequently $`F_d`$ is injective onto the positive integers. Since $`0`$ has no predecessor, its forward orbit cannot repeat (cancel the initial iterates of any putative repetition). Distinct nonnegative integers tend to infinity as a sequence in the sense relevant here: any finite bound can contain only finitely many distinct terms.

On the block $`[2^k,2^{k+1}-1]`$ there is exactly one exit edge (its head is $`2^{k+1}`$) and no internal predecessor of $`2^k`$. Every other vertex has an internal predecessor. Therefore the restriction is exactly one finite path from $`2^k`$ to $`2^{k+1}`$, together with directed cycles. The global $`0`$ orbit traverses every such path because $`F_d(0)=1`$ and no block can be skipped. This proves the claimed classification of starting values. For odd $`d`$, $`F_d(x)=x+1`$ for $`x<d`$, and $`F_d(d)=1+(d\mathbin{\mathrm{xor}} 1)=d`$. In fact $`T_d(d-1)=T_d(d)=d-1`$, so the parity condition for injectivity itself is exact.

## Fixed points, for any divisor

For an optional exact check of the periodic part, $`F_d`$ has exactly $`d`$ fixed points, namely

```math
d\cdot 2^{1+v_2(r)}-r,\qquad 1\le r\le d.
```

Indeed $`x>0`$ is fixed iff $`\lfloor x/d\rfloor=x\mathbin{\mathrm{xor}}(x-1)=2^{k+1}-1`$, where $`k=v_2(x)`$. Write $`x=d2^{k+1}-r`$. The quotient condition is precisely $`1\le r\le d`$, and the valuation condition is precisely $`v_2(r)=k`$. This gives a bijection. The fixed-point count is companion to the divergence result, not a second slot.

No case sweep is used in the theorem. The "direct integer replay" of the inversion, block decomposition and fixed-point identities mentioned in the draft is not bundled; every statement above is instead checked in Lean 4 (`formalization/KiwiLean/Wave60_4.lean`: `zero_orbit_diverges_iff_even`, `odd_zero_orbit`, `divisor_six_zero_orbit_diverges`; `Wave60_4Orbits.lean`: `classify_even_seed`, `unbounded_iff_zero_tail`, `dyadic_block_unique_exit`, `dyadic_path`, `fixed_parameter`, `all_fixed_parameter`, `fixed_count`; see [`formalization/SCOPES.md`](../../../formalization/SCOPES.md)). Computation role: **NONE**.

## Prior work and what is new

The question is the conjecture "As n -> infinity, a(n) -> infinity" in [OEIS A182418](https://oeis.org/A182418) (Ratushnyak, 2012). The same statement is recorded without proof for the divisors 2, 4 and 8 in [A182310](https://oeis.org/A182310), [A182417](https://oeis.org/A182417) and [A182419](https://oeis.org/A182419); for 2 and 8 those entries already note that a(n−1) is recoverable from a(n) (the C program of A182310 tests the reversion), which is the injectivity mechanism used here, and for d=2 the map T_2 is the binary Gray code. Invertibility of x ↦ x xor (x≫j), i.e. d=2^j, is the standard xorshift fact. What this writeup adds is the triangular-inversion argument for every even d (in particular d=6, the open OEIS case), the exact parity criterion with the odd-d fixed tail, the classification of all seeds for even d, and the fixed-point parametrization. No earlier proof for d=6 or general even d was found (OEIS, MathOverflow/MSE, arXiv searches; see the review report).
