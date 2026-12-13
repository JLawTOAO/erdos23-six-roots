"""Check mathematical bodies under the standalone rule of Left to Solve.
Pass the path to the proof tree and the trusted pinned lint.py.
Local modules are linted individually. The guard is a separate verifier.
Lean compiles the exact files, not these lint views.
"""
from pathlib import Path as P
import hashlib as H,sys,subprocess as SP,tempfile,re,json
assert __debug__
proof,tool=map(P,sys.argv[1:])
sha=lambda b:H.sha256(b).hexdigest()
toolHash=sha(tool.read_bytes())
if toolHash!='645bbcc96e42ac63cff41ed7d66c285e5e08a56fed3b77a5731b5b5557f6f044':raise ValueError("linter source hash")
data={}
for n in (proof/'order.txt').read_text().split():
 if n=='GuardAll':continue
 b=(proof/'lean'/(n+'.lean')).read_bytes()
 assert not re.search(rb'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b',b),n
 out=[];opts=[]
 for l in b.decode().splitlines():
    if l.startswith(('#print axioms ','#check ')):continue
    if l.startswith('import ') and not l.startswith('import Mathlib.'):continue
    if re.fullmatch(r'set_option (maxRecDepth|maxHeartbeats) [0-9]+',l):
        if l not in opts:opts.append(l)
        continue
    if opts and re.match(r'^(def |lemma |theorem |abbrev |noncomputable def )',l):
        out.extend(k+' in' for k in opts)
    out.append(l)
 view=('\n'.join(out)+'\n').encode()
 with tempfile.TemporaryDirectory() as t:
    f=P(t)/(n+'.lean')
    f.write_bytes(view)
    p=SP.run([sys.executable,'-I','-B','-X','utf8',str(tool),'--code',str(f)],capture_output=True)
    result=json.loads(p.stdout)
    if p.returncode or not result['ok']:raise RuntimeError((n,result['errors'][:2]))
    data[n]=dict(source=sha(b),standalone=sha(view),passed=True)
print(json.dumps(dict(linter=toolHash,modules=len(data),results=data),indent=1))
