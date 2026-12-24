# Prime-power proofs by packing whole colors into simplex rays

> **Verification campaign (2026-12):** VERIFIED; the uniform family (r=2) is also contained in the all-count families of [08](08-signed-witness-criterion.md) — [report](../../review/reports/p1e.md)

The prime proof used cohomological cloning to split a color capacity across rays. At a prime power, local cloning can fail, but a direct simplex-ray construction still works when the capacities of whole colors can be packed into the rays. The selective slack calculation makes this strictly more useful than just requiring an exact packing at threshold one.

## General criterion

Let n be a prime power, use an arbitrary dimension d and group size k, and suppose there are d−r heavy colors of size at least n, for r≥2, with other colors having sizes c_i<n and total S≥nr. Define T=S/n, H=1+(T−r)/(r−1), and b_i=ceil(c_i/H)−1. It suffices to find thresholds h_i≥H such that

1. the adjusted caps ceil(c_i/h_i)−1 can be partitioned, as whole entries, into r packets each totaling at most n−1;
2. sum_i b_i(h_i−H)<1.

Use the continuous equal-total power diagram and balance the heavy colors. In each cell mark the excess above h_i multiplied by the positive deficit below r for the sum of its light color masses capped at one. Thus at most r−1 marks are positive in a cell. Assign the r packets to the r rays of a simplex in R^(r−1), and let a cell's vector be the sum of its marks times the assigned rays. Center the cell vectors across cells. Include the heavy balancing vectors; this is a symmetric-group equivariant configuration test valued in W_n^(d−1), so has a zero for prime-power n by [Karasev–Hubard–Aronov, Theorem 1.10](https://arxiv.org/abs/1306.2741).

At a zero all the ray vectors equal. Each row's nonnegative ray representation has at least one zero coordinate and is unique with that normalization. If the common vector is nonzero, at least one ray must appear in all n rows. That contradicts the packet cap n−1. Thus all marks vanish. In a deficient cell every light mass is at most its h_i; its deficit is at most the sum, over its colors above H, of their excesses above H, since at most r−1 exceed one and (r−1)(H−1)=T−r. Color i can exceed H in at most b_i rows. This gives aggregate deficit less than one. The [integer witness/filler max flow](README.md#two-common-elementary-steps) rounds the limiting allocation with no deficit, and limiting pairwise planes give strict hull disjointness. No cloning or group-cohomology calculation is required.

## A uniform family of prime-power counts

In any dimension d≥3, suppose r=2 (so exactly d−2 heavy colors of size at least n) and there are exactly three light colors of sizes B,x,y<n, where B=n−t, and their total is 2n+j, j≥0. Put the B color in one packet. For the other packet H=1+j/n and x+y=nH+t. Let L=b_x+b_y; strictness gives L<n+t/H. If L≤n−1 we need no relaxation.

- **t=1, any j:** the only possible excess is L=n. Both caps are positive (each individually is below n). The remainders x−b_x H and y−b_y H are positive and sum to one. Raise the better color's threshold to its population divided by its cap. Its cap drops by one at exact fractional cost equal to its remainder, strictly less than one.
- **t=2, positive j coprime to n:** we have L≤n+1. If L=n+1, raise both thresholds to drop both caps, at total cost 2−H<1. If L=n, the remainders sum to two. The smaller is below one unless both are one. That equality would force b_x j/n and b_y j/n to be integers, impossible since the caps are positive, below n, and gcd(j,n)=1.

Thus the conjecture holds for every prime-power group count under either of these stock conditions, with no geometric assumptions and no restriction on the common group size. The tight eight-group stock (6,5,5) has t=2 and j=0 and is not included: the selective relaxation there costs exactly one.

## Prior work and what is new

- **Not new.** The zero of every Σ_n-equivariant map F_n(R^d)→W_n^{⊕(d−1)} for prime-power n is [Karasev–Hubard–Aronov, Theorem 1.10](https://arxiv.org/abs/1306.2741) (attributed there to Fuchs, Vassiliev and Karasev); continuous equal-mass site-indexed power diagrams are KHA §2; smoothing and flow rounding are from Blagojević–Rote–Steinmeyer–Ziegler ([arXiv:1705.03953](https://arxiv.org/abs/1705.03953), §§2–3). For k=d the uniform family has d+1 colors and is covered by [Kano–Kynčl, Theorem 4](https://arxiv.org/abs/1503.06856); for prime n everything here is covered by [02](02-prime-groups.md).
- **New here.** The whole-color packing of marker caps into simplex rays with selective thresholds (general criterion, any r≥2) at prime-power n, which needs no cloning. The uniform r=2 family is the same arithmetic as the signed two-packet criterion of [08](08-signed-witness-criterion.md), which proves it for every n; what this note adds beyond 08 is the general criterion with r≥3 packets at prime powers. No earlier statement was found (see the report).
- **Reproducibility.** No computation is used. The arithmetic of the uniform family was rechecked exactly for all n≤60 in the verification campaign (scratch check, see the report).
