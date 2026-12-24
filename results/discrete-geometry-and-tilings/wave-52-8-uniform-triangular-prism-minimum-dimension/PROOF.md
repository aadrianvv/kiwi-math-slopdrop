> **ID:** `Wave 52.8` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2021
> **Target / Source:** [Kagey MSE 4039962](https://math.stackexchange.com/q/4039962)
> **Verification Status:** ✅ `KiwiLean.Wave52_8.wave52_8_ranked_closure` proves `LatticePrism n 1 ↔ 5 ≤ n` and the shared 3D/4D rational height-ratio norm criterion for every positive ratio. The strict two-module cold replay passed with 3 allowed-axiom reports. [Lean scope and replay](../../../formalization/WAVE52-8-SCOPE.md).
> **Scope & Prior-Work Credit:** Credits Feb 2021 MSE answer (no Z^3, constructs Z^5) and Mar 2021 comment announcing no Z^4 without posted proof; retained scope is the written Z^4 exclusion and norm criterion.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-52-8.md)

---

# A uniform triangular prism needs five integer coordinates

**Answer to the question.** A right triangular prism whose nine edges all have the same length can be embedded (at some scale) with all vertices in the integer lattice if and only if the ambient dimension is at least five. This supplies the missing four-dimensional proof in [Peter Kagey's 2021 question](https://math.stackexchange.com/questions/4039962/do-there-exist-uniform-triangular-prisms-with-all-vertices-in-mathbb-z3). The posted answer already rules out dimension three and gives a five-dimensional example; a public comment also states nonexistence in dimension four without a proof. We credit all of that, not a new priority claim on the bare conclusion.

**Stronger result.** For a nondegenerate right prism with equilateral base, put T=(height/side length)². Such a prism admits a rational (equivalently, integral up to an overall dilation) realization in four dimensions if and only if it does in three, and this occurs exactly when

```math
2T = s^2 + 3r^2 \qquad \text{for some } r,s\in\mathbb{Q}.
```

Equivalently, 2T is a positive norm from Q(sqrt(-3)); it is necessarily rational. In particular no right triangular prism of this type has minimum lattice dimension exactly four.

## Four dimensions: quaternion rescaling and rational rotations

Translate a base vertex to zero. Write u,v for the two outgoing base edges and w for the perpendicular height vector. If the squared base side length is m then

```math
u \cdot u = v \cdot v = m, \quad u \cdot v = m/2, \quad u \cdot w = v \cdot w = 0, \quad w \cdot w = Tm.
```

For rational coordinates, m>0 is rational. Every positive rational m/2 is a sum of four rational squares: if it is p/q for positive integers p,q, use Lagrange's four-square theorem on pq and divide coordinates by q. Rational quaternion multiplication by a quaternion of that norm squared scales all dot products by m/2, by the four-square multiplicative identity and polarization. It is an invertible rational similarity. Applying its inverse normalizes the base side squared to 2.

There is a rational orthogonal map taking the normalized pair (u,v) to

```math
u_0=(1,1,0,0),\qquad v_0=(1,0,1,0).
```

To see this explicitly, unequal rational vectors x,y of the same norm are carried one to the other by the Householder reflection across the hyperplane with normal x−y. First send u to u0. Then send the image of v−u/2 to v0−u0/2 by a reflection in their difference, which is perpendicular to u0 and therefore fixes u0. Use the identity if the relevant pair is already equal.

Now perpendicularity to u0,v0 forces w=(r,−r,−r,s), of squared length 3r²+s². The required height is squared length 2T. This proves necessity; the same coordinates construct the prism whenever the equation is rationally soluble. Clearing denominators converts rational coordinates to integer coordinates at the same ratio.

At T=1, write the supposed relation as s0²+3r0²=2d² in coprime integers. Modulo three it first forces 3|s0,d. Dividing by three then forces 3|r0, a contradiction. This excludes dimension four and, by adding a zero coordinate, every smaller dimension. The previously posted five-dimensional construction consists of the six vectors formed from a standard basis vector in the first three coordinates and either (0,0) or (1,1) in the final two; all three base edges and the height have length sqrt(2). Append zeros for larger dimensions.

## Three dimensions: the same condition

Let u,v,w be as above in rational three-space. The rational normal n=(2/m)(u×v) has squared length 3. A rational Householder reflection sends it to (1,1,1). After this reflection the base plane is x+y+z=0, and the height vector is a rational scalar t times (1,1,1). If u=(a,b,−a−b), then m=2(a²+ab+b²)=2 Norm(a+bζ), where ζ=(1+sqrt(-3))/2 and Norm is the field norm. Thus

```math
2T = \frac{3t^2}{\mathrm{Norm}(a+b\zeta)}
```

is a norm, since 3=Norm(sqrt(-3)), rational t²=Norm(t), and norms are multiplicative and closed under division.

Conversely, if 2T=Norm(γ)>0, choose the plane vector u corresponding to z=sqrt(-3)/γ under the rational linear isomorphism a+bζ↦(a,b,−a−b). Its squared norm is 2 Norm(z)=3/T. Multiplication by ζ in this plane rotates by 60°, so take the base edges corresponding to z and ζz. Take height vector (1,1,1); its squared norm is 3, making the required ratio T. This constructs a rational (hence lattice up to dilation) prism in three dimensions. Finally, writing γ=s+r sqrt(-3) gives Norm(γ)=s²+3r², exactly the four-dimensional criterion.

## Source and novelty boundaries

**Precise credits (verification campaign).** Dimension three and the five-dimensional example: answer 4040124 by RavenclawPrefect (25 Feb 2021) to the source question, via a cross product and Legendre's three-square theorem. Nonexistence in dimension four: asserted without proof in a comment by cnikbesku on the question (6 Mar 2021, "In $`\mathbb{Z}^4`$, there is no solution too"); a June 2021 request for the write-up went unanswered. The same user's [MSE 4046005](https://math.stackexchange.com/q/4046005) (2 Mar 2021) asks for a decision procedure for rational zeros of quaternary forms, i.e. the Hasse–Minkowski route to the four-dimensional case. General background: every finite set with rational squared distances spanning $`\mathbb{R}^d`$ embeds in $`\mathbb{Q}^{d+3}`$ ([MO 385361](https://mathoverflow.net/q/385361), answers of YCor and W. Sawin, 2021), which gives dimension six here, not five or four.

Known: the 2021 three-dimensional obstruction for the uniform case, the five-dimensional witness, and an unproved assertion about dimension four in the discussion. The rational quaternion/orthogonal normalization proves that missing case and yields the stronger dimension-three-versus-four and height-ratio classification. Searches of the question ID, author wording, mathematical preprint and formal proof repositories, hidden discussion comments retrieved via the Stack Exchange API, and the prior-wave archive located no matching published proof or ratio theorem. The whole proof is analytic.
