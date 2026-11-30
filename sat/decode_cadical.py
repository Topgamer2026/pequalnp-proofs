import sys
from cnfmodel import build
from sim import TARGET
from verify import check
s=int(sys.argv[1]); logfile=sys.argv[2]
c=build(s,[(TARGET>>t)&1 for t in range(128)],strict=True,distinct=False)
d=c.v.obj2id
pos=set()
for line in open(logfile):
    if line.startswith('v '):
        for tok in line.split()[1:]:
            try:
                x=int(tok)
            except ValueError: continue
            if x>0: pos.add(x)
gates=[]
for j in range(s):
    op='a' if d[f'and_{j}'] in pos else ('o' if d[f'or_{j}'] in pos else 'n')
    dj=7+j+1
    k0=next((k for k in range(dj) if d[f'sel_{j}_0_{k}'] in pos),None)
    k1=next((k for k in range(dj) if d[f'sel_{j}_1_{k}'] in pos),None)
    gates.append((op,k0,k1))
print('gates raw',gates)
conv=[]
for j,(op,a,b) in enumerate(gates):
    conv.append(({'a':'and','o':'or','n':'not'}[op], [a] if op=='n' else [a,b]))
got,bad=check(conv)
print('bad',len(bad),'pop',got.bit_count())
if not bad:
    import json
    json.dump({'gates':[[o,list(ins)] for o,ins in conv],'output':7+s-1},open(f'circuit{s}.json','w'))
    print('saved circuit%d.json'%s)
