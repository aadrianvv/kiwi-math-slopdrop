# Critical colorings when the rim is strictly shorter

Use the notation of the [cycle–wheel proof](PROOF.md). For all sufficiently large $n$ and $2\le m<n$ consider a red–blue coloring of $K_{4n-2}$ containing neither a red $C_{2n}$ nor a blue $W_{2m}$. Here $W_{2m}$ has $2m+1$ vertices.

**Structure.** There is a partition into two parts of size $2n-1$ with at most one red edge between them. Each part induces a Hamilton-connected red graph.

**Consequence.** The star-critical Ramsey number in the convention of *added* edges is exactly
$$
 r_*(C_{2n},W_{2m})=2n+m.
$$
This means that adjoining a vertex of degree $2n+m$ to $K_{4n-2}$ forces one of the two targets under every coloring, and degree one smaller can fail. The proof does not cover $m=n$.

For a related result on odd rims, see [Liu and Chen, Star-Critical Ramsey Numbers of Cycles Versus Wheels](https://doi.org/10.1007/s00373-021-02343-4). The rims here have even length throughout.

## Structure proof

Applying the cycle Ramsey bound inside a blue neighborhood as before gives minimum red degree at least $2n-1-m\ge n$. If the red graph is 2-connected, §§2–4 of the cycle–wheel proof give a forbidden cycle or wheel. Indeed every argument there still works on $4n-2$ vertices. In the short-link test $5n-10>4n-2$, the clusters cover at least $.999(4n-2)$ vertices, the exceptional set costs at most $.001(4n-2)$ in the degree sum, and all comparisons with $2n$ have linear slack.

If the graph is disconnected take its components. Otherwise delete a cut vertex $x$ and take the resulting components. In either case each has size at least $n$. Three or more give a blue wheel with hub in one component and rim in two others. With exactly two, every vertex has at most $m-1$ blue neighbors within its own component, since $m$ such neighbors together with $m$ vertices of the other component would supply a blue rim. A component of size $a$ thus has internal minimum red degree at least $a-m$. For $a\ge 2n$ this exceeds $a/2$, forcing the forbidden red cycle by Dirac and Bondy.

In the disconnected case both sizes must therefore be $2n-1$. In the cut-vertex case they are $2n-1$ and $2n-2$. In either case each part of size $2n-1$ has minimum internal red degree at least $n$ and so is Hamilton-connected by the classical degree-sum criterion. In the cut-vertex case $x$ consequently has at most one red neighbor in the larger component, since a Hamilton path between two such neighbors would close through $x$. In particular $x$ has at least $m$ blue neighbors there, hence at most $m-1$ blue neighbors in the smaller component. Place $x$ with the smaller component. Its internal red degree there is at least $2n-1-m\ge n$. All other vertices of that part have internal red degree at least $n$ by the original minimum degree. This gives the claimed partition.

## Adding one vertex

If the original clique avoids the targets, use the partition just proved. Two red edges from the extra vertex into either part give the red cycle by Hamilton-connectedness. If its degree is $2n+m$ and each part receives at most one red edge, each part receives at least $2n+m-(2n-1)=m+1$ edges of either color combined, hence at least $m$ blue edges. Some part has strictly more than $m$ blue neighbors, since $2n+m-2>2m$ for large $n$. Choose $m$ from this larger supply avoiding the possible endpoint of the sole red cross edge, and any $m$ from the other part. Their complete blue bipartite graph supplies the rim.

Conversely take two red cliques of size $2n-1$ with all cross edges blue. Join the new vertex by one red edge into each clique, and by blue edges to $2n-2$ further vertices of one and $m-1$ further vertices of the other. The total degree is $2n+m-1$. No red cycle can use the new vertex. Its own blue neighborhood has no $C_{2m}$ by the smaller side size. Every old vertex has blue neighbors only in the opposite clique and possibly the new vertex, which induce a subgraph of a star in blue. This proves sharpness.
