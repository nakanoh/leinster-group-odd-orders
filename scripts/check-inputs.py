"""Compare the two original certificates, the recorded orbit output and the public Lean data."""
import ast
import hashlib
import json
import re
from math import gcd, prod
from pathlib import Path

def insist(condition, context):
    if not condition:
        raise ValueError(context)

hashes = {s[66:]:s[:64] for s in Path('logs/inputs.log').read_text().splitlines()}
def rows(name, source):
    data = Path('evidence',name+'.json').read_bytes()
    insist(hashlib.sha256(data).hexdigest()==hashes['cases/leinster/'+source+'certificate.json'], name)
    return json.loads(data)['cases']

main = rows('cyclic','')
two = rows('two-prime','two/')
groups = {}
for line in Path('logs/source-checks.log').read_text().splitlines():
    if 'orbital representatives ' in line:
        groups[int(line.split()[1])]=ast.literal_eval(line.split('representatives ')[1])
challenge = Path('Challenge.lean').read_text()
shared = Path('Leinster/Statement.lean').read_text().split('end LeinsterGroup')[0]
insist(challenge.startswith(shared),'shared statement definitions')
entries = re.findall(r'⟨(\d+), (\d+), (\d+), (\d+),\s*(\[[\d,\s]+\])⟩',challenge)
insist(len(main)==len(groups)==len(entries)==9,'number of rows')
insist(sum(map(len,groups.values()))==37,'number of representatives')
table = []
for line in Path('README.md').read_text().splitlines():
    if line.startswith('| ') and line.count('|')==8 and line[2].isdigit():
        table.append([int(k.replace(',','')) for k in line.split('|')[1:-1]])
insist(len(table)==9, 'README table')
for i,(entry,c) in enumerate(zip(entries,main),1):
    order,count,m,n=map(int,entry[:4])
    rr=ast.literal_eval(entry[4])
    insist((order,count,m,n,rr[0])==tuple(c[k] for k in ('order','normal_count','m','n','r')), i)
    insist(m*n==order and order%2==1 and c['normal_sum']==2*order and m==prod(c['primes']),i)
    coords=[[r%p for p in c['primes']] for r in rr]
    insist(coords==groups[order] and coords[0]==c['scalars'], i)
    insist(table[i-1]==[order,m,n,rr[0],count,2*order,len(rr)],i)
    for r in rr:
        insist(gcd(m,r-1)==1 and pow(r,n,m)==1 and 1<r<m,i)
        for p,t in zip(c['primes'],c['periods']):
            insist(pow(r,t,p)==1 and all(pow(r,k,p)!=1 for k in range(1,t)),i)
    print(f'PASS row {i} order={order} normal={count} total={2*order} actions={len(rr)}')
extra=re.findall(r'TwoPrime (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)',challenge)
insist(len(two)==len(extra)==5,'second table')
for row,c in zip(extra,two):
    insist(tuple(map(int,row))==tuple(c[k] for k in ('p','q','n','a','b','order','normal_count')),row)
    insist(c['order'] in groups and 2*c['order']==c['normal_sum'],row)
    for p,r,t in [(c['p'],c['a'],c['t']),(c['q'],c['b'],c['u'])]:
        insist(pow(r,t,p)==1 and all(pow(r,k,p)!=1 for k in range(1,t)),row)
    print(f'PASS two-prime action {c["order"]} ({c["a"]}, {c["b"]})')
print('PASS two input hashes, nine rows, 37 exact scalar tuples, five two-prime descriptions')
