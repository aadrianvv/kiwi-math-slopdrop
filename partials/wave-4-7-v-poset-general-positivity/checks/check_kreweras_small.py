from itertools import permutations

def kreweras(m):
    for w in set(permutations("A"*m+"B"*m+"C"*m)):
        if all(u.count("A") >= max(u.count("B"),u.count("C"))
               for u in (w[:i] for i in range(len(w)+1))):
            yield w

def pro(w):
    i=next(i for i in range(1,len(w)) if w[:i+1].count("A") in
           (w[:i+1].count("B"),w[:i+1].count("C")))
    return w[1:i]+("A",)+w[i+1:]+w[i:i+1]

def fixed(m):
    for w in kreweras(m):
        v=w
        for _ in range(2*m):
            v=pro(v)
        if v==w:
            yield "".join(w)

assert sorted(fixed(1)) == ["ABC","ACB"]
assert sorted(fixed(2)) == ["AABBCC","AACCBB","ABACCB","ACABBC"]
print("Length-three and length-six fixed-word lists verified.")
