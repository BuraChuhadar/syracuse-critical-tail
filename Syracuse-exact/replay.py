"""Replay the Syracuse preprint from source using a pinned mathlib search path."""
from pathlib import Path
import argparse
import concurrent.futures as cf
import os
import re
import subprocess
import sys
import tempfile
import time

root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--jobs",type=int,default=2,help="Parallel Lean processes")
parser.add_argument("--prebuilt-tao",type=Path,help="Optional root of an already compiled matching TaoCollatz tree")
parser.add_argument("--analytic",action="store_true",help="Skip the large native check and the final combination")
args=parser.parse_args()
if args.jobs<1: parser.error("Use at least one job")
pre=args.prebuilt_tao.resolve() if args.prebuilt_tao else None
os.chdir(root)
env=os.environ.copy()
env.setdefault("LEAN_NUM_THREADS","4")
base={"propext","Classical.choice","Quot.sound"}
native=base|{"checked17._native.native_decide.ax_1_1"}
reports={}
start=time.monotonic()

def run(cmd,wd):
    p=subprocess.run(cmd,cwd=wd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    s=p.stdout.decode("utf8","replace")
    if p.returncode or "declaration uses 'sorry'" in s or "sorryAx" in s:
        raise RuntimeError(f"{cmd} failed with code {p.returncode}\n{s}")
    return s

v=run(["lean","--version"],root)
if "4.36.0" not in v: raise SystemExit("Expected Lean 4.36.0")
print(v.strip(),flush=True)
def vendor(m):return m.startswith("TaoCollatz.")
def stem(m):return Path(m.replace(".","/"))
def source(m):return (root/"vendor" if vendor(m) else root)/stem(m).with_suffix(".lean")
deps={}
def visit(m):
    if m in deps:return
    src=source(m).read_text(encoding="utf8")
    imports=re.findall(r"^import ([\w.]+)",src,re.M)
    deps[m]={d for d in imports if d!="Std" and not d.startswith("Mathlib.")}
    for d in sorted(deps[m]):visit(d)
if args.analytic:
    visit("Exact3")
else:
    visit("Verified3")
ready=set()
if pre:
    for m in deps:
        if not vendor(m):continue
        raw=source(m).read_bytes().replace(b"\r\n",b"\n")
        if raw!=(pre/stem(m).with_suffix(".lean")).read_bytes().replace(b"\r\n",b"\n"):
            raise SystemExit(f"source mismatch for {m}")
        if not (pre/stem(m).with_suffix(".olean")).is_file():raise SystemExit(f"missing object for {m}")
        ready.add(m)
    print("Using",len(ready),"previously compiled upstream modules with matching sources",flush=True)

def compile_one(m):
    path=stem(m)
    (obj/path.parent).mkdir(exist_ok=True,parents=True)
    cmd=["lean","-R",".","-o",str(obj/path.with_suffix(".olean"))]
    if vendor(m):cmd.append("-DautoImplicit=false")
    if m=="Table":cmd+=["-c",str(obj/"Table.c")]
    if m=="Certificate":
        lib=obj/("Table"+(".dll" if sys.platform=="win32" else ".dylib" if sys.platform=="darwin" else ".so"))
        flags=[] if sys.platform=="win32" else ["-fPIC"]
        run(["leanc","-O3",*flags,"-shared","-o",str(lib),str(obj/"Table.c")],root)
        cmd.append("--load-dynlib="+str(lib))
    cmd.append(str(path.with_suffix(".lean")))
    return run(cmd,root/"vendor" if vendor(m) else root)

with tempfile.TemporaryDirectory(prefix="syracuse-proof-") as tmp:
    obj=Path(tmp).resolve()
    paths=[str(obj)]+([str(pre)] if pre else [])+[env.get("LEAN_PATH","")]
    env["LEAN_PATH"]=os.pathsep.join(paths)
    todo=set(deps)-ready
    def priority(m):
        if m in ("Table","Projection","Power","Integral","Cells"):return (0,m)
        if m=="Certificate":return (1,m)
        if vendor(m):return (2,m)
        return (3,m)
    with cf.ThreadPoolExecutor(args.jobs) as pool:
        active={}
        while active or todo:
            for m in sorted(todo,key=priority):
                if len(active)>=args.jobs:break
                if deps[m]<=ready:
                    print(f"{time.monotonic()-start:7.1f}  checking {m}",flush=True)
                    active[pool.submit(compile_one,m)]=m
                    todo.remove(m)
            if not active:raise SystemExit(f"blocked modules {todo}")
            done,_=cf.wait(active,return_when=cf.FIRST_COMPLETED)
            for f in done:
                m=active.pop(f)
                log=f.result()
                if log.strip():print(log.rstrip(),flush=True)
                for name,axioms in re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]",log):
                    used={x.strip() for x in axioms.split(",")}
                    if not used<=native:raise SystemExit(f"unexpected axioms in {name}: {used}")
                    reports[name]=used
                ready.add(m)
targets={"TaoCollatz.fine_scale_mixing","Syracuse.finite_variation",
         "Syracuse.cylinder_eq_law","Syracuse.series_reduction","Syracuse.integrable_overlap",
         "Syracuse.Peak.peak_bound","Syracuse.Peak.block_decay","Syracuse.RenewalPair.finite_tail",
         "Syracuse.bounded_increments","Syracuse.finite_overlap","Syracuse.coefficient_pos",
         "Syracuse.tail_exact","Syracuse.exact_law","Syracuse.energy_step_bound","Syracuse.any_exact"}
if not args.analytic:
    targets.update({"Syracuse.analytic_theorem","Syracuse.critical_reduction","Syracuse.from_variation"})
for name in targets:
    if reports.get(name)!=base:raise SystemExit(f"unexpected axiom report for {name}")
if not args.analytic:
    for name in ("Syracuse.checked17","Syracuse.end_to_end","Syracuse.any_density",
                 "Syracuse.if_convergent","Syracuse.exact_certified"):
        if reports.get(name)!=native:raise SystemExit(f"unexpected axiom report for {name}")
print("PASS", "Syracuse.exact_law" if args.analytic else "Syracuse.exact_certified",
      len(ready),"modules in dependency closure,", round(time.monotonic()-start,1),"seconds")

