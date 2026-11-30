N = 22759609243129570540865671900730193919
TARGET = N & ((1<<128)-1)
FULL = (1<<128)-1
NIN = 7
def eval_circuit(gates, output=None, n=NIN):
    # gates: list (op,a,b), op in 'a','o','n'; a,b wire indices; absent wire reads false
    ws = [sum(1<<m for m in range(128) if (m>>i)&1) for i in range(n)]
    for op,a,b in gates:
        va = ws[a] if a < len(ws) else 0
        vb = ws[b] if b < len(ws) else 0
        if op=='a': v = va & vb
        elif op=='o': v = va | vb
        elif op=='n': v = FULL ^ va
        ws.append(v)
    if output is None: output = len(ws)-1
    return ws[output] if output < len(ws) else 0
def errors(gates, output=None):
    return (eval_circuit(gates, output) ^ TARGET).bit_count()
