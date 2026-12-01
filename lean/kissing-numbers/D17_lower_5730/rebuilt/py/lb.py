# usage: python3 lb.py Module   (builds proj/LongTable/Module.lean to .olean; reports time and peak RSS)
import sys, subprocess, time, resource, os
proj='/home/claude/explore_sym/proj'
m=sys.argv[1]
os.makedirs(f'{proj}/.lake/build/lib/lean/LongTable',exist_ok=True)
t=time.time()
r=subprocess.run(['bash','-lc',f'source ~/.elan/env && cd {proj} && lake env lean -o .lake/build/lib/lean/LongTable/{m}.olean -i .lake/build/lib/lean/LongTable/{m}.ilean LongTable/{m}.lean'],capture_output=True,text=True)
dt=time.time()-t; rss=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/1024
print(r.stdout[-3000:], r.stderr[-3000:])
print(f'RESULT {m} rc={r.returncode} time={dt:.1f}s peakRSS={rss:.0f}MB chars={len(open(f"{proj}/LongTable/{m}.lean").read())}')
with open('/home/claude/explore_sym/builds.log','a') as f: f.write(f'{m} rc={r.returncode} time={dt:.1f}s peakRSS={rss:.0f}MB\n')
