# Failure of the weak threshold on an edge of zero curvature

The eleven vertices are numbered 0 through 10. The graph is simple, with the nineteen edges in the first column of the table below. Root it at 0. Its distance layers, in order, are

    {0}, {1,9}, {2,3}, {4,5,10}, {6,8}, {7}.

Let Q(Y) keep exactly those vertices of Y with at least as many children in Y as parents. We have Q(V) = {0,1,2,3,5,6,9}. Initially 3 has two parents and three children, and 5 has one parent and two children. Both have degree five, so their normalized radial Laplacians coincide at 1/5. After the first threshold, 3 and 5 each have one remaining child. Hence the second threshold keeps 5 and drops 3, its only parent.

The following table certifies nonnegative Ollivier–Ricci curvature. In each row for the edge x→y, the flow has outgoing minus incoming mass at every vertex equal to N times the difference between the two half-lazy one-step laws from x and y. The last column is its total mass sent across edges. As this never exceeds N, integrating against any 1-Lipschitz function gives a difference of expectations at most one. For the edge 3→5 the radial distance function witnesses equality, so curvature is zero there.

| Edge | N | Flow along edges with multiplicities | Cost |
|---|---:|---|---:|
| 0→1 | 12 | 9→2 × 1, 0→1 × 4, 9→3 × 2, 1→2 × 1 | 8 |
| 0→9 | 12 | 1→2 × 2, 0→9 × 4, 1→3 × 1, 9→3 × 1 | 8 |
| 1→3 | 30 | 0→9 × 3, 2→4 × 3, 1→3 × 13, 2→10 × 3, 0→1 × 2, 3→5 × 3, 1→2 × 1 | 28 |
| 9→3 | 30 | 0→1 × 5, 2→4 × 3, 9→3 × 12, 2→10 × 3, 1→3 × 1, 3→5 × 3, 1→2 × 1 | 28 |
| 1→2 | 24 | 0→9 × 3, 3→10 × 2, 1→2 × 10, 3→4 × 2, 0→1 × 1, 2→4 × 1, 2→10 × 1 | 20 |
| 9→2 | 24 | 0→1 × 4, 3→10 × 2, 9→2 × 9, 3→4 × 2, 1→2 × 1, 2→4 × 1, 2→10 × 1 | 20 |
| 3→4 | 30 | 1→2 × 3, 9→2 × 3, 10→5 × 2, 3→4 × 10, 2→4 × 2, 10→2 × 1 | 21 |
| 3→10 | 40 | 1→2 × 4, 4→5 × 4, 9→2 × 4, 3→10 × 15, 5→8 × 3, 2→10 × 3, 10→8 × 2 | 35 |
| 3→5 | 10 | 3→5 × 5, 1→3 × 1, 5→6 × 1, 9→2 × 1, 2→10 × 1, 10→8 × 1 | 10 |
| 5→4 | 30 | 6→5 × 3, 5→4 × 12, 8→5 × 1, 10→2 × 5, 5→3 × 2, 8→10 × 2 | 25 |
| 5→10 | 40 | 4→2 × 4, 6→8 × 4, 5→10 × 14, 8→10 × 3, 5→3 × 1, 10→2 × 1 | 27 |
| 5→6 | 30 | 3→5 × 3, 5→6 × 15, 4→5 × 3, 10→8 × 3, 5→8 × 1, 6→7 × 3, 8→7 × 2 | 30 |
| 5→8 | 40 | 3→10 × 3, 4→5 × 4, 5→6 × 4, 5→8 × 16, 10→8 × 2, 3→5 × 1, 6→7 × 3, 8→7 × 2 | 35 |
| 6→7 | 12 | 5→8 × 1, 6→7 × 4, 5→6 × 1 | 6 |
| 6→8 | 24 | 6→8 × 9, 8→10 × 2, 5→10 × 1, 7→8 × 1 | 13 |
| 2→4 | 24 | 1→3 × 3, 10→5 × 3, 9→3 × 2, 2→4 × 9, 3→5 × 1, 9→2 × 1 | 19 |
| 2→10 | 8 | 2→10 × 4, 1→3 × 1, 4→5 × 1, 9→2 × 1, 10→8 × 1 | 8 |
| 10→8 | 8 | 10→8 × 4, 2→10 × 1, 8→7 × 1, 3→5 × 1, 5→6 × 1 | 8 |
| 7→8 | 8 | 7→8 × 3, 8→10 × 1, 6→5 × 1 | 5 |
