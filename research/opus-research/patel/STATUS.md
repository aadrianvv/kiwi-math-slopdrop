# Status: Patel's problem (Pondicherry 2006, printed p. 276)

**Verdict: SOLVED, with sharp β = α(2p−2α−1)/(2(p−1−α)) for all integers p ≥ 2 and 0 < α < (p−1)/2. The value is a direct corollary of published theorems, so it is not claimed as new.** Full proof: [PROOF.md](PROOF.md). AI-generated research draft; not peer reviewed.

## The problem as printed
From https://www.math.utu.fi/projects/pondicherry/pondy06_openprob.pdf (layout normalised, wording unchanged):

> J. Patel, India: Problem: Let p = 2, 3, . . . and 0 ≤ α < p. Define S*_p(α) = { f(z) = z^p + a_{p+1}z^{p+1} + ··· is analytic in |z| < 1 and Re(zf′(z)/f(z)) > α in |z| < 1 }. Let K_p(α) denote the class of p-valently convex functions of order α. It has been shown by Nunokawa that K_p(0) ⊄ S*_p(β), β > 0. On the other hand, MacGregor has shown that K(α) ⊆ S*(β), 0 ≤ α < 1, β = 0, where K(α) := K_1(α) and similarly for S*(β). If 0 < α < (p−1)/2, then find a sharp value of β > 0 such that K_p(α) ⊂ S*_p(β). Note that the last relation is known for α satisfying (p−1)/2 ≤ α < p.

("β = 0" is as printed.) The list does not spell out K_p(α). The standard definition is Re(1 + zf″/f′) > α, as in Nunokawa, RIMS Kôkyûroku 1164 (2000), 69–72.

## Known range (p−1)/2 ≤ α < p
β = p / ₂F₁(1, 2(p−α); p+1; 1/2), sharp. Source: S. Ponnusamy, Ann. Univ. Mariae Curie-Skłodowska Sect. A 42 (1988), 105–113, Theorem (b) with n = p, β = 1, γ = 0, B = −1, A = 1−2α/p ([PDF](https://dlibra.umcs.lublin.pl/Content/31816/download)). Its condition is A < 1/p, i.e. α > (p−1)/2; at equality q = p/(1−z) and β = p/2. For p = 1 it agrees numerically with the MacGregor / Wilken–Feng formula. Patel's list gives no reference, so this source is an identification, not his citation.

## Findings
1. The Briot–Bouquet subordination zf′/f ≺ q holds for all 0 < α < p, since its hypothesis is only Re h > 0. For α < (p−1)/2 only the positive-measure step that evaluates inf Re q fails.
2. inf Re q in the open range is a case of Küstner, JMAA 334 (2007), 1363–1385 (item 4 of the zbMATH review, with a = p, b = 2(p−α), c = p+1). It equals the candidate.
3. A self-contained proof was written: Re(q − A/(1−z) − c) > 0 by a touching-point argument on a Riccati equation, then univalence of q and domination.

## Routes that do not work
* Jack's lemma against the half-plane Re P > β gives only Nunokawa's smaller value.
* Showing that 1/φ, φ = F(1,−b;p+1;z), has positive Taylor coefficients works for b ≤ 1. It cannot work in general: for b = 2, φ is a quadratic with non-real zeros, so the coefficients of 1/φ change sign.

## Checks
`python check.py` (numpy, mpmath, sympy; a few minutes). Expected output:

```
exact identities: ok
77 pairs (p,alpha): min(Re q - beta) = 1.35e-12 ; min Re r = 1.35e-12 ; max |Re q - beta| at theta = 1e-5*pi (p>=2): 3.33e-6
4000 random members: min over samples of Re(zf'/f) - beta = 0.0456
```

## Literature search
Searched: OpenAlex (keywords; works citing Küstner 2002, Küstner 2007 and Dziok 1997, titles only), zbMATH Open, arXiv, Zenodo, general web, and a web search restricted to hexagonmath.org (its /search page was not queried). No statement of the sharp β for Patel's range was found.

Not reached: full text of Küstner 2007 (publisher page; its theorem is quoted from the zbMATH review); Dziok, Demonstratio Math. 1997; Mocanu–Ripeanu–Şerb, LNM 1013 (1983); Miller–Mocanu 1985 and their monograph; two JIPAM papers on p-valent classes (the links returned an HTML page instead of the PDF). The exact-phrase arXiv and Zenodo queries returned no records, which is weak evidence.
