from fractions import Fraction

a = (-21, 13, 11, -8, -24, -4, 2, 14, -29)
Y = []
for m in range(1, 512):
    y = tuple((m >> j) & 1 for j in range(9))
    if sum(u*v for u,v in zip(a,y)) in (0,1):
        Y.append(y)
assert [''.join(map(str,y)) for y in Y] == [
    '011010000','010101000','111001100','001101100','001010010',
    '101001010','110100110','010011110','011100011','010000111']
assert all(3 <= sum(u) <= 5 for u in Y)
assert all(any(x > y for x,y in zip(u,v)) for u in Y for v in Y if u != v)

def det(rows):
    A = [list(map(Fraction,row)) for row in rows]
    d = Fraction(1)
    for i in range(len(A)):
        k = next((k for k in range(i,len(A)) if A[k][i]), None)
        if k is None:
            return 0
        if k != i:
            A[k],A[i] = A[i],A[k]
            d = -d
        d *= A[i][i]
        for j in range(i+1,len(A)):
            c = A[j][i]/A[i][i]
            A[j] = [v-c*w for v,w in zip(A[j],A[i])]
    return d

assert det([(1,)+y for y in Y]) == 1
assert det([(y[1]*y[2],)+y for y in Y]) == -1

print("K0277 gate certificate passed")
