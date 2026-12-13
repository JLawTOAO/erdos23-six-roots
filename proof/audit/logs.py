"""Check the declared audit surface and ordered coverage. Auxiliary to Lean."""
from pathlib import Path
import re, json, sys, hashlib
if not __debug__: raise RuntimeError('Python assertions must be enabled')
proof,out=map(Path,sys.argv[1:])
def read(p):return p.read_text(encoding='utf8')
def h(p):return hashlib.sha256(p.read_bytes()).hexdigest()
names=read(proof/'order.txt').split()
assert len(set(names))==len(names)
allowed={'propext','Quot.sound','Classical.choice'}
covered=0
data={}
named={}
for k,n in enumerate(names):
 src=proof/'lean'/(n+'.lean')
 assert h(src)==h(out/src.name)
 s=read(src)
 for dep in re.findall(r'^import (\S+)',s,re.M):
    assert dep in names[:k] or dep=='Lean' or dep.startswith('Mathlib.'),dep
 assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b|^\s*axiom\s',s,re.M),n
 log=read(out/(n+'.log'))
 assert 'error:' not in log and 'error(' not in log and 'sorry' not in log,n
 ax={}
 for key,words in re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]",log):
    a=sorted(x.strip() for x in words.split(',') if x.strip())
    assert set(a)<=allowed,key
    ax[key]=a
 for key in re.findall(r"'([^'\n]+)' does not depend on any axioms",log):ax[key]=[]
 for key in re.findall(r'^#print axioms (\S+)',s,re.M):
    assert any(u==key or u.endswith('.'+key) for u in ax),(n,key)
 for key,a in ax.items():
    assert key not in named or named[key]==a
    named[key]=a
 if n.startswith('UBlock'):
    for i,l,r in re.findall(r'^lemma batch(\d+) : part strongCheck (\d+) (\d+) = true',s,re.M):
        assert covered==int(i)==int(l)<int(r) and 'Whole.batch'+i in ax
        covered=int(r)
 if n=='GuardAll':
    assert 'OMA guard: ok' in log and '#oma_guard proof SixRoots.universal_six SpecClosure.universal' in s
    assert set(ax['SixRoots.universal_six'])==allowed
 seconds=re.search(r'real\s+(\d+)m([\d.]+)s',log)
 data[n]=dict(source=h(src),axioms=ax,seconds=round(60*int(seconds[1])+float(seconds[2]),3) if seconds else None,
              warnings=log.count('warning:'))
assert covered==1897 and 'GuardAll' in data and 'Whole.strict_table' in named
result=dict(modules=len(data),distinctNamed=len(named),graphComparisons=covered,statementGuard=True,
            theorem='SixRoots.universal_six',axioms=named['SixRoots.universal_six'],checks=data)
with (out/'audit.json').open('x',encoding='utf8') as f:json.dump(result,f,indent=2,ensure_ascii=False)
print({k:v for k,v in result.items() if k!='checks'})
