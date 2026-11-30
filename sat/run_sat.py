import sys, time
from pysat.solvers import Solver
from pysat.formula import CNF
from cnfmodel import build, decode_with_pool
from sim import TARGET

s = int(sys.argv[1])
strict = '--relaxed' not in sys.argv
solvername = sys.argv[2] if len(sys.argv)>2 else 'cadical195'
budget = int(sys.argv[3]) if len(sys.argv)>3 else 1000000
t0=time.time()
target = [(TARGET>>t)&1 for t in range(128)]
c = build(s, target, strict=strict)
print(f"built s={s} strict={strict} vars={c.v.top} clauses={len(c.clauses)} build_time={time.time()-t0:.1f}s", flush=True)
cnf = CNF(from_clauses=c.clauses)
with Solver(name=solvername, bootstrap_with=cnf) as slv:
    slv.conf_budget(budget)
    t1=time.time()
    res = slv.solve_limited(expect_interrupt=True)
    print("result", res, "time", round(time.time()-t1,2), "conflicts", slv.accum_stats().get('conflicts'), flush=True)
    if res:
        gates = decode_with_pool(c, set(slv.get_model()), s)
        print("gates", gates, flush=True)
