> **ID:** `Wave 46.5` · **Category:** Partial Theorem
> **Field:** Permutations, words and enumeration · **Source Year:** 2025
> **Target / Source:** [MathOverflow 491045](https://mathoverflow.net/q/491045)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits MO 491045 linear construction and sqrt lower scale; retained contribution is the anisotropic n^(3/4) bound.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-46-5.md)

---

# A sublinear coloring with no two-by-two subgrid having both diagonals constant

**Substantial partial to [MathOverflow 491045](https://mathoverflow.net/questions/491045/minimum-colouring-of-grid-with-no-2-by-2-minors-with-monochromatic-diagonals?r=31) (2025).** There is an explicit coloring of an $`n\times n`$ grid using $`O(n^{3/4})`$ colors and avoiding every two-by-two subgrid whose diagonals are each constant (whether the two colors agree or not). The post's upper bound was linear. The exact minimum and matching order are not claimed.

**Source question.** MO 491045 (WRayn, 2025-04-14, no answers) asks for "the least integer $`k`$ such that there exists a $`k`$-colouring of the squares so that there is no 2 by 2 subgrid with monochromatic diagonals (i.e. there does not exist distinct rows $`i, i'`$ and distinct columns $`j, j'`$ such that squares at $`(i,j)`$ and $`(i',j')`$ are the same colour and squares at $`(i,j')`$ and $`(i',j)`$ are the same colour)". The post proves $`k=\Omega(\sqrt n)`$ and $`k\le 3n/4+7`$; a comment by the asker (2026-05-19) notes that the Joos–Mubayi colourings give $`k\le 2n/3+o(n)`$. In graph language: colour the edges of $`K_{n,n}`$ so that no 4-cycle is coloured $`abab`$ (with $`a=b`$ allowed). The result below improves the upper bound from linear to $`O(n^{3/4})`$; the gap to $`\Omega(\sqrt n)`$ remains open.

## Construction

Let $`s`$ be a power of 2; let $`L`$ be the field of size $`s`$ and $`K`$ its quadratic extension, of size $`s^2`$. There is an $`L`$-bilinear form $`B:K\times K\to L`$ with $`B(z,z)\ne0`$ for every $`z\ne0`$: in coordinates $`K=L+Lu`$ choose $`u`$ with irreducible polynomial $`u^2+u+\gamma`$, and set

```math
B(b,d)=b_0d_0+b_0d_1+\gamma b_1d_1 .
```

Then $`B(z,z)=z_0^2+z_0z_1+\gamma z_1^2`$, nonzero unless both coordinates vanish by irreducibility. Existence of $`\gamma`$ also follows from the additive map $`v\mapsto v^2+v`$ having image of size $`s/2`$.

Index rows by $`(a,b)\in K^2`$ and columns by $`(x,y)\in K^2`$. Give the entry the color

```math
\bigl(t(a,b;x,y),g(a,b;x,y)\bigr),\qquad
t=y+ax+b,\qquad g=B(b+ax,y)+B(b,ax).
```

There are at most $`|K|\,|L|=s^3`$ colors for $`s^4`$ rows and columns.

## Verification

Suppose rows $`(a,b),(a',b')`$ and columns $`(x,y),(x',y')`$ form a forbidden rectangle. The sum of the four $`t`$ values is zero (equal diagonals in characteristic two). Direct cancellation gives $`(a+a')(x+x')=0`$. Thus $`a=a'`$ or $`x=x'`$.

If $`a=a'`$, put $`\delta=b+b'\ne0`$. Diagonal equality of the $`t`$ coordinates gives $`y+y'+a(x+x')=\delta`$. In the sum of the four $`g`$ coordinates, the term $`B(ax,y)`$ depends only on the column and cancels. The remaining terms add by bilinearity to

```math
B(\delta,y+y')+B(\delta,a(x+x'))=B(\delta,\delta)\ne0.
```

But equal diagonal colors require that sum to be zero.

If $`x=x'`$, the term $`B(b,ax)`$ depends only on the row and cancels. Set $`\delta=(b+ax)+(b'+a'x)`$; diagonal equality gives $`\delta=y+y'\ne0`$ as columns are distinct. The sum of the four $`g`$ coordinates is now also $`B(\delta,\delta)\ne0`$. This is the same contradiction.

For arbitrary $`n`$, take the least power of 2 with $`s^4\ge n`$ and restrict to an $`n\times n`$ subgrid. Then $`s^3<8 n^{3/4}`$ for $`n>1`$. The bound is constructive and not based on checking finitely many grid orders.

## Prior work and what is new

The standard monochromatic-$`C_4`$ argument in the question gives an $`\Omega(\sqrt n)`$ lower bound. [Joos–Mubayi](https://arxiv.org/abs/2208.12563) answer a *stronger* generalized Ramsey problem which requires at least three colors on every $`C_4`$. Here only the pattern with both diagonals constant is prohibited; two-colored stripes and other nonalternating patterns are allowed. Searches for the exact alternating pattern, exponent, algebraic form and source ID in earlier waves, literature and public proof/Lean catalogs located no matching sublinear bound. The characteristic-two coloring with a quadratic-extension refinement is the claimed contribution, not the known lower bound or an exact solution.

The lower bound $`\Omega(\sqrt n)`$ and the linear constructions ($`3n/4+7`$ in the post; $`2n/3+o(n)`$ from Joos–Mubayi, *Ramsey theory constructions from hypergraph matchings*, arXiv:2208.12563, via the asker's 2026 comment, for the stronger condition that every $`C_4`$ gets at least three colours, whose lower bound $`2n/3`$ is due to Axenovich, Füredi and Mubayi, J. Combin. Theory Ser. B 79 (2000)) are prior. The verification campaign (2026-12) found no earlier sublinear construction for the weaker $`abab`$-free condition. What this writeup adds is the explicit $`O(n^{3/4})`$ colouring over $`\mathbb F_{s^2}`$ with the anisotropic form $`B`$ (first sublinear upper bound found). No computation is needed; the campaign confirmed by brute force over all row pairs that the colouring is valid with exactly $`s^3`$ colours for $`s=2`$ ($`16\times16`$, 8 colours) and $`s=4`$ ($`256\times256`$, 64 colours) (not bundled).
