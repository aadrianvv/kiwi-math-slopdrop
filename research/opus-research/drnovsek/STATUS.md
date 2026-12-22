# Drnovšek–Kandić Question 4.4 (working status)

*AI-generated research draft. Not peer reviewed.*

**Verdict so far: NOT SOLVED (work in progress).**

Source: R. Drnovšek, M. Kandić, *Positive operators as commutators of positive operators*, Studia Math. 245 (2019), [arXiv:1707.00882](https://arxiv.org/abs/1707.00882).

> **Example 4.3.** Let {w_i} be a decreasing sequence of positive real numbers converging to 0 slowly enough that the series Σ w_i is divergent. Then the matrix C [w_i on the superdiagonal] defines a weighted shift on the space l² that is a quasinilpotent compact positive operator.
>
> **Question 4.4.** Is it possible to express the operator C from Example 4.3 as a commutator AB − BA of positive operators A and B with at least one of them compact?

The weights are arbitrary (decreasing, null, non-summable), the space is l², positive means entrywise nonnegative, and either factor may be the compact one.

## Plan
1. f(n) = min ‖A‖‖B‖ over nonnegative upper triangular n×n A, B with [A,B] = Jordan block J_n. If f(n) → ∞, slow weights give a negative answer. If f is bounded, try a block construction.
2. Exact inequality on every interval p<q, with D = A+B, R = (λ−D)^{-1}, λ > max diagonal: Σ_i w_i R_{p,i}R_{i+1,q} = (AR−RA)_{pq} ≤ (AR)_{pq}.
