"""SAT encoding of exact-size fanin-2 AND/OR/NOT circuits for f.

Model matches PEqualNP.CircuitLowerBounds: wires 0..6 inputs; gate j (0-based)
produces wire 7+j and reads only wires 0..6+j-1 (later indices read false).
Gate ops allowed: and (empty=true), or (empty=false), not of first input.
We restrict to canonical minimal-form gates:
  AND: both inputs real, or both absent (constant true)
  OR : both inputs real
  NOT: input real or absent (absent -> constant true); second slot absent
Identical real inputs to AND/OR are forbidden (identity gate, removable).
No duplicate inputs. Output wire = last gate wire.
"""
from pysat.formula import IDPool

class Cnf:
    def __init__(self):
        self.v = IDPool()
        self.clauses = []
    def new(self, name):
        return self.v.id(name)
    def add(self, *lits):
        self.clauses.append(list(lits))
    def atmostone(self, lits):
        for i in range(len(lits)):
            for j in range(i+1, len(lits)):
                self.add(-lits[i], -lits[j])
    def exactlyone(self, lits):
        self.add(*lits)
        self.atmostone(lits)

def build(s, target, strict=True, ninputs=7, distinct=False):
    c = Cnf()
    T = len(target)  # number of input points (128); target[t] is bool
    N = ninputs + s
    # wire truth-table variables (inputs fixed below)
    wv = [[c.new(f'w{w}_{t}') for t in range(T)] for w in range(N)]
    def unit(lit): c.add(lit)
    for i in range(ninputs):
        for t in range(T):
            unit(wv[i][t] if (t>>i)&1 else -wv[i][t])
    # gate op variables
    op = []
    for j in range(s):
        a,o,n = c.new(f'and_{j}'), c.new(f'or_{j}'), c.new(f'not_{j}')
        c.exactlyone([a,o,n])
        op.append((a,o,n))
    # selectors and mux outputs
    sel = [[], []]  # sel[l][j] = list of length (8+j) [real wires 0..6+j-1, absent at 7+j]
    val = [[], []]
    for j in range(s):
        d = ninputs + j + 1   # number of selector options (real 0..ninputs+j-1 + absent)
        for l in range(2):
            sels = [c.new(f'sel_{j}_{l}_{k}') for k in range(d)]
            c.exactlyone(sels)
            sel[l].append(sels)
            vs = [c.new(f'val_{j}_{l}_{t}') for t in range(T)]
            val[l].append(vs)
            for t in range(T):
                for k in range(d-1):
                    # sel_k -> (val_t <-> wv[k][t])
                    c.add(-sels[k], -wv[k][t], vs[t])
                    c.add(-sels[k], wv[k][t], -vs[t])
                # absent -> val false
                c.add(-sels[d-1], -vs[t])
        a,o,n = op[j]
        # NOT: second selector must be absent (NOT ignores further inputs)
        c.add(-n, sel[1][j][d-1])
        # AND: one absent => both absent; OR: no absent
        for k in range(d-1):
            c.add(-sel[0][j][k], -sel[1][j][k])  # no identical real inputs
        for l in (0,1):
            c.add(-o, -sel[l][j][d-1])  # OR requires real inputs
        for k in range(d-1):
            c.add(-a, -sel[0][j][k], -sel[1][j][d-1])  # AND: slot0 real -> slot1 real
            c.add(-a, -sel[1][j][k], -sel[0][j][d-1])  # AND: slot1 real -> slot0 real
        # gate semantics per point
        out = wv[ninputs+j]
        v0, v1 = val[0][j], val[1][j]
        for t in range(T):
            # AND: out <-> v0 & v1
            c.add(-a, -out[t], v0[t])
            c.add(-a, -out[t], v1[t])
            c.add(-a, -v0[t], -v1[t], out[t])
            # OR: out <-> v0 | v1
            c.add(-o, -out[t], v0[t], v1[t])
            c.add(-o, -v0[t], out[t])
            c.add(-o, -v1[t], out[t])
            # NOT: out <-> !v0
            c.add(-n, -v0[t], -out[t])
            c.add(-n, v0[t], out[t])
    # output wire = last gate wire
    for t in range(T):
        unit(wv[N-1][t] if target[t] else -wv[N-1][t])
    # every gate must feed a later gate (or be output); strict minimality
    if strict:
        for j in range(s):
            if j == s-1: continue
            readers = []
            for j2 in range(j+1, s):
                for l in range(2):
                    readers.append(sel[l][j2][ninputs+j])
            c.add(*readers)
        for i in range(ninputs):
            readers = []
            for j in range(s):
                for l in range(2):
                    readers.append(sel[l][j][i])
            c.add(*readers)
    if distinct:
        # In a minimal circuit every wire computes a different Boolean function
        # (a gate duplicating an existing function is removable).
        for w1 in range(N):
            for w2 in range(w1+1, N):
                eqs = []
                for t in range(T):
                    e = c.new(f'eq_{w1}_{w2}_{t}')
                    eqs.append(-e)
                    c.add(-e, -wv[w1][t], wv[w2][t])
                    c.add(-e, wv[w1][t], -wv[w2][t])
                    c.add(e, wv[w1][t], wv[w2][t])
                    c.add(e, -wv[w1][t], -wv[w2][t])
                c.add(*eqs)
    return c

def decode(model, s, ninputs=7):
    m = set(model)
    gates=[]
    var = lambda name: None
    # recover by name via pool
    pool = None
    return gates

def decode_with_pool(c, model, s, ninputs=7):
    p = c.v
    gates=[]
    for j in range(s):
        a,o,n = p.id(f'and_{j}'), p.id(f'or_{j}'), p.id(f'not_{j}')
        op = 'a' if a in model else ('o' if o in model else 'n')
        k = -1
        d = ninputs+j+1
        for idx in range(d):
            if p.id(f'sel_{j}_0_{idx}') in model: k=idx; break
        k2 = -1
        for idx in range(d):
            if p.id(f'sel_{j}_1_{idx}') in model: k2=idx; break
        gates.append((op,k,k2))
    return gates
