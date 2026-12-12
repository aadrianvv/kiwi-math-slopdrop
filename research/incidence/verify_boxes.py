"""Exact upper certificates for boxes.md. Python 3, no dependencies."""
from fractions import Fraction


def axis_certificate():
    # A two-digit key jk (possibly with leading zero omitted) indexes a pair.
    entries = [
        {1: 32, 3: 4, 11: 80, 12: 106, 13: 20},
        {0: 44, 1: 96, 2: 55, 3: 29},
        {0: 88, 1: 2, 2: 9, 3: 95, 11: 52, 12: 26},
        {1: 2, 2: 68, 3: 4, 7: 97, 17: 31},
        {7: 35, 8: 132, 18: 35},
    ]
    I = range(9)
    T = [[[0 for k in I] for j in I] for i in I]
    for i, row in enumerate(entries):
        for jk, value in row.items():
            j, k = divmod(jk, 10)
            T[i][j][k] = T[i][k][j] = value
            T[8-i][8-j][8-k] = T[8-i][8-k][8-j] = value
    for i in I:
        assert sum(T[i][j][k] for j in I for k in I) == 404
        for j in I:
            for k in I:
                if T[i][j][k]:
                    assert min(abs(i+j-8), abs(i+k-8)) >= 2
    line = max(Fraction(9*sum(T[i][j][k] for i in I), 404)
               for j in I for k in I)
    bisector = max(Fraction(9*sum(T[i][j][k] for i in I for j in I for k in I
                                if i+j+1 == m), 202*abs(9-m))
                   for m in range(1, 18) if m != 9)
    print("Axis line and bisector bounds", line, bisector)
    assert max(line, bisector) <= Fraction(297, 101)


def diagonal_certificate():
    N = 1536
    R = N*N
    # Common integer scale D for p, Q, kappa and g.
    D = 4200*R**4
    kappa = 31*D//50

    def p(m):
        """D times p(m/R)."""
        return 600*R*m*(8*R*R+2*R*m-3*m*m)

    def Q(m):
        """D times Q(m/R)."""
        return 50*m*m*(48*R*R+8*R*m-9*m*m)

    def upper(num, den):
        """Upward rounding in units of 10^-10."""
        return (10**10*num+den-1)//den

    present = missing = bisector = 0
    for i in range(N):
        base = kappa*(N-i-1)//N
        row_present = row_missing = 0
        for j in range(N):
            g = base+Q(i*j)+Q(i*(N-j-1))
            bisector += upper(16*(i+1)*D, 7*N**3*g)
            den = N*N*g*g
            row_present += upper((i+1)*p((i+1)*(j+1))**2, den)
            row_missing += upper((i+1)*kappa*kappa, den)
        present = max(present, row_present)
        missing = max(missing, row_missing)
    print("Diagonal bounds in units of 10^-10", present, missing, bisector)
    assert 101*max(present, missing, bisector) < 297*10**10


if __name__ == "__main__":
    axis_certificate()
    diagonal_certificate()
