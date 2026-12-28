"""Check the public theorem declarations in this development beyond the main interface."""
from pathlib import Path
import json
import re
import subprocess
import tempfile

names = []
for path in sorted(Path('Leinster').glob('*.lean')):
    matches = re.findall(r'^(?:@\[simp\] )?theorem ([A-Za-z0-9_]+)\b',path.read_text(),re.M)
    names.extend('OddOrder.'+name for name in matches)
names += json.load(open('comparator.json'))['theorem_names']
if len(names)!=len(set(names)):
    raise ValueError('repeated declaration name')
allowed = set(json.load(open('comparator.json'))['permitted_axioms'])
with tempfile.TemporaryDirectory() as tmp:
    script = Path(tmp)/'Inspect.lean'
    script.write_text('module\nimport Solution\n'+''.join('#print axioms '+name+'\n' for name in names))
    proc = subprocess.run(['lean',str(script)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(proc.stdout,end='')
    proc.check_returncode()
    for name in names:
        if "'"+name+"' does not depend on any axioms" in proc.stdout:
            continue
        match = re.search(re.escape(name)+r"' depends on axioms:\s*\[([^\]]+)\]",proc.stdout)
        if not match or not set(re.split(r',\s*',match[1].strip())) <= allowed:
            raise ValueError(name)
    print('PASS public theorem dependency audit',len(names))
