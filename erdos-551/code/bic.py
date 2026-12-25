# For Lemma E branch (beta2): max |A|+|C| over "bad bicliques" (every x in A, y in C, x != y is a bad pair), per config.
# Reads ordfail lines "o i j H .. G ..".  Prints the overall max and B (max bad degree).
import sys
from collections import defaultdict
bad=defaultdict(lambda: defaultdict(int))
for fn in sys.argv[1:]:
    for line in open(fn):
        p=line.split(); i,j=int(p[1]),int(p[2]); key=' '.join(p[3:])
        bad[key][i]|=1<<j; bad[key][j]|=1<<i
best=0; arg=None; B=0
for key,d in bad.items():
    N={v:m|(1<<v) for v,m in d.items()}
    B=max(B,max(bin(m).count('1')-1 for m in N.values()))
    for x,mx in N.items():
        els=[v for v in range(64) if mx>>v&1]
        if 2*len(els)<=best: continue
        for sub in range(1,1<<len(els)):
            C=[els[q] for q in range(len(els)) if sub>>q&1]
            A=-1
            for y in C: A&=N.get(y,1<<y)
            tot=len(C)+bin(A&((1<<64)-1)).count('1')
            if tot>best: best=tot; arg=(key,C,A)
print("configs",len(bad),"B",B,"max |A|+|C|",best,arg)
