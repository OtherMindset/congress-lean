import resource, subprocess, sys, time, json, os
# usage: meas.py <module> ... (run in /home/claude/explore_gen/proj); builds LongTable/<module>.lean with lean -o, one JSON line per module
for m in sys.argv[1:]:
    t = time.time()
    r0 = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    p = subprocess.run(["flock", "/home/claude/lean.lock", "bash", "-c",
        f"source ~/.elan/env; cd /home/claude/explore_gen/proj; python3 -c \"import resource,subprocess,sys,time;t=time.time();p=subprocess.run(['lake','env','lean','-o','.lake/build/lib/lean/LongTable/{m}.olean','LongTable/{m}.lean'],capture_output=True,text=True);print(__import__('json').dumps(dict(module='{m}',seconds=round(time.time()-t,1),peak_mb=round(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/1024),rc=p.returncode,output=(p.stdout+p.stderr).strip()[:1500])))\""],
        capture_output=True, text=True)
    print(p.stdout.strip() or p.stderr.strip(), flush=True)
