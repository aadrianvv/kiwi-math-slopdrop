a40='0110220220110330330110330330110220220110'
a44='01020211333323030102122120103232133311202010'
assert len(a40)==40 and len(a44)==44
for s,deltas in ((a40,[0,1]),(a44,[0])):
 for a in range(1,len(s)+1):
  for b in range(a,len(s)+1):
   for t in deltas:
    z=a+b+t
    if z<=len(s):
     assert not(s[a-1]==s[b-1]==s[z-1])
print('Checked explicit [1,41) interval coloring and [1,44] integer coloring.')
