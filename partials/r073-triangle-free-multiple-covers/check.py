seeds=["-+-- +-+- -+-- -+++ -+++","-+-+ -+-+ -+-+ -+-+ -+-+","-++- +--+ +--+ -++- --++"]
pairs=[(i,j) for i in range(5) for j in range(4)]
M=[]
for s in seeds:
 v=dict(zip(pairs,[1 if c=='+' else -1 for c in s.replace(' ','')]))
 orbit=set()
 for a,b in pairs:
  vals=[v[(i+a)%5,(j+b)%4] for i,j in pairs]
  orbit.add(tuple(z*vals[0] for z in vals))
 print(len(orbit),[sum(c[i] for c in orbit) for i in range(12)])
 M.extend(orbit)
for i in range(20):
 for j in range(i):
  assert sum(c[i]*c[j] for c in M)==(-5 if i//4==j//4 else -1)
