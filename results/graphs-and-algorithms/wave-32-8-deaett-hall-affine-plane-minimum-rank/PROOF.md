> **ID:** `Wave 32.8` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2017
> **Target / Source:** [Deaett–Hall (2017), Question 5.3 — STS(9) / AG(2,3) incidence graph (arXiv:1708.07741)](https://arxiv.org/abs/1708.07741)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check_affine_plane_rank.py`](checks/check_affine_plane_rank.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** [Hold resolved: Cleared as credited application] Minimum complex semidefinite rank 15 for the incidence graph of STS(9) = AG(2,3) (order 3, 9 points — NOT order 9). Direct combination of Deaett–Hall Q5.3/Thm. 4.4, Hesse SIC coordinates, and Stacey triple-products; real-rank equality unclaimed.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# The STS(9) = AG(2,3) incidence graph has complex minimum semidefinite rank 15

**Published question answered in full.** Deaett–Hall [Question 5.3 (2017)](https://arxiv.org/abs/1708.07741) asks whether only the Heawood graph attains their lower bound, and specifically whether the incidence graph of the Steiner triple system of order nine admits a faithful orthogonal representation in C^15. It does. The Heawood graph is not unique. This is a separate target and proof from Question 5.1: that answer computes a combinatorial forcing parameter and only gives a rank lower bound of 14 here.

## Construction

Let ω be a primitive cube root of unity. Take nine vectors in C^3 in three families indexed by i=0,1,2:
    A_i=(0,1,−ω^i), B_i=(−ω^i,0,1), C_i=(1,−ω^i,0).
Take twelve blocks: one for each of the three whole families and each of the nine triples (A_i,B_j,C_k) with i+j+k=0 mod 3. Every pair belongs to exactly one block, so this is the unique Steiner triple system of order nine. This is the classical Hesse SIC / affine-plane configuration (e.g. [Tabia–Appleby](https://arxiv.org/abs/1304.8075)); its classical coordinates are not part of the novelty claim.

Write g_pq=〈v_p,v_q〉, conjugate-linear in the first entry. The nine squared norms equal 2. For p≠q, |g_pq|=1: in one family the value is 1+ω or 1+ω²; different families have just one overlapping coordinate, contributing a root of unity with sign. Each block triple is dependent: same-family triples lie in a coordinate plane, while the determinant with columns A_i,B_j,C_k is 1−ω^(i+j+k). For any block ordered as (p,q,r), the Gram determinant is 0=8−6+2 Re(g_pq g_qr g_rp). The triple product has modulus 1, hence is exactly −1.

Work in C^12 ⊕ C^3: the block vertices have vectors (e_B,0), one coordinate per block. Each point p is assigned V_p=(a_p,v_p). In block B ordered (p,q,r), set the B coordinates of a_p,a_q,a_r to 1,−g_pq,−g_pr respectively and set all others to zero. This yields exactly the incidence pattern against block vertices, and all block vectors are mutually orthogonal. For two distinct point vertices, the only common nonzero block coordinate is their unique shared block. Its inner-product contribution cancels their C^3 inner product: immediate for (p,q) and (p,r), and for (q,r) because the identity g_pq g_qr conjugate(g_pr)=−1 gives conjugate(g_pq)g_pr=−g_qr. Thus every distinct point pair is orthogonal. This is a faithful representation in dimension 15. Deaett–Hall Theorem 4.4 supplies the matching lower bound b+3=12+3=15, so the minimum is exactly 15.

## Novelty screen

The geometric nine-vector configuration, its affine-plane structure, and its block triple-product values are known from the SIC literature. The claim here is the explicit incidence-pattern representation and the resulting full answer to Question 5.3. Targeted searches on the exact question, its cite, affine-plane minimum semidefinite rank, Hesse SIC and public GitHub/Lean material found the published question and classical related ingredients but no matching representation or prior full answer. Questions 5.2 and 5.4 remain separate.
