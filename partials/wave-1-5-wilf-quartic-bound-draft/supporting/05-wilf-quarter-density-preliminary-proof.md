# Wilf’s conjecture at quarter density: preliminary proof

## Claim and scope

For a numerical semigroup S with multiplicity m≥414, embedding dimension e≥m/4 and conductor c, e·|S∩[0,c)|≥c. This concerns all conductors and does not assume anything about gcd(m,a₂). The e≥m/3 case is Eliahou’s known theorem. The new part of this draft is the previously arithmetically restricted interval m/4≤e<m/3. It does not settle Wilf’s conjecture globally or the leftover finite range of multiplicities (unbounded conductor).

The immediate comparison is Chatterjee–Mandal–Mohan, [Wilf’s Conjecture Revisited](https://arxiv.org/html/2612.02495v1), Theorem 1.3 and Corollary 1.7(a), which reach the band at m≥210 when a₂ has order ≥4 modulo m. Failing *that* arithmetic condition means order 2 or 3 (never 1, since a₂ is a minimal generator distinct from m); it does not mean merely gcd(m,a₂)>1, as noncoprime cases can have large order. Their other criteria may already cover some low-order cases. Broader priority is not yet certified. For comparison with earlier work consult [Moscariello–Sammartano](https://arxiv.org/abs/1408.5331) and the [Eliahou 2024 conference statement](https://imns2024.uca.es/wp-content/uploads/2024/06/imns2024-eliahou.pdf), where the quarter-density result is restricted to m dividing c.

## Setup

Write the Apéry set modulo m by increasing numerical value as 0=w₀<w₁<⋯<w_{m−1}=W. Then w₁=a₂ and c=W−m+1. Write q=⌊W/m⌋, and for w in the Apéry set put f_w=⌊w/m⌋. The count from the residue whose Apéry representative is w is exactly ⌊(W−w)/m⌋: from w through F=W−m there are max(0,1+⌊(F−w)/m⌋) such points, equal to the displayed floor since w≤W. The residue of 0 contributes q; any other w contributes at least q−f_w−1. It suffices to obtain |S∩[0,c)|≥4q, since c≤qm and e≥m/4.

There are m−e composite Apéry elements, because exactly e−1 positive Apéry elements are minimal generators. If w is composite, in any expression w=u+v with u,v>0 in S both summands are in the Apéry set (otherwise w−m∈S). Consequently if m−e>binom(Y,2), then W≥w_Y+a₂: otherwise every composite arises from a pair among w₁,…,w_{Y−1}, of which there are binom(Y,2) with repetition. In particular w₄,…,w_Y each contribute at least ⌊a₂/m⌋ in this event.

## Order k≥4 (also covered by the cited paper at m≥210)

Put f=⌊a₂/m⌋≥1. The multiples a₂, 2a₂, 3a₂ give distinct nonzero residues, so the first three positive Apéry quotients sum to at most 6f+3. If m≥210 and e<m/3, then m−e>140>binom(15,2)=105. Thus, retaining w₀,…,w₁₅, we get at least 4q−3−(6f+3)+12f≥4q.

## Order k=2 (m≥330)

Put H=⟨a₂ mod m⟩, and b=w₂. Then b is outside H and b+a₂ represents a fourth distinct residue alongside 0,a₂,b. Put f=⌊b/m⌋≥1. Since w₃≤b+a₂ and ⌊a₂/m⌋≤f, the first three positive Apéry quotients sum to at most 4f+1.

For any k, a composite Apéry element admitting a positive summand with residue in H is not the least numerical Apéry element in its H-coset: its other summand is a smaller element in the same H-coset. Hence there are at most m−m/k such composites. Here at least m/2−e>55 composites admit no such decomposition. In any decomposition of one of these both summands are outside H, hence ≥b. If W<w₁₁+b, both summands would lie among w₁,…,w₁₀, giving at most binom(11,2)=55 possible sums. Therefore W≥w₁₁+b; the eight residues of w₄,…,w₁₁ contribute at least f each. Total count is at least 4q−3−(4f+1)+8f=4q+4f−4≥4q.

## Order k=3 (m≥414)

Take b to be the least numerical Apéry element outside H. At least one composite admits no decomposition with a positive H-summand, because m−e>2m/3. Therefore W≥2b, and ⌊b/m⌋≤⌊q/2⌋. The latter follows from W/m<q+1, so b/m<(q+1)/2.

Write f=⌊a₂/m⌋≥1. The six integers ja₂ and b+ja₂ for j=0,1,2 represent six different residues. Their own values bound their Apéry representatives from above. The first three residue counts are bounded below by q, q−f−1, q−2f−2; the other three by q−⌊q/2⌋−jf−j−1 for j=0,1,2. Thus their combined count is ≥6q−3⌊q/2⌋−6f−9. When q≥12f+18, this is ≥4q.

Otherwise, the first three positive Apéry quotients sum to at most f+(2f+1)+⌊q/2⌋≤9f+9, since a₂,2a₂,b represent three distinct nonzero residues. As m−e>276=binom(24,2), the standard bound gives W≥w₂₄+a₂, so w₄ through w₂₄ give ≥21f together. Adding the first four residues yields ≥4q−3−(9f+9)+21f≥4q. 

## Next

1. Check subsequent literature and submissions around Eliahou’s result and all previously established quarter-density cases. Quantify where the proof is not already covered by other sufficient conditions.
2. Consider improving the m threshold by using the exact remainders for orders two and three and combining the six-residue bound with the low-index reserve. Avoid arbitrary fixed-size exhaustive work unless it reduces to a symbolic certificate (conductor is unbounded).
3. Reuse the coset-composite lemma at other density bands; the limiting case is high subgroup order relative to the density threshold.
