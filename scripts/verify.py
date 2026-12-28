"""Offline checks on a built checkout. Run with lake env python3 scripts/verify.py."""
from pathlib import Path
import concurrent.futures, json, os, re, subprocess, tempfile

def need(ok, detail):
    if not ok:
        raise RuntimeError(detail)

def run(cmd):
    return subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

files = sorted(Path('Leinster').rglob('*.lean')) + [Path('Solution.lean'), Path('Challenge.lean')]
config = json.loads(Path('comparator.json').read_text())
names = config['theorem_names']
allowed = set(config['permitted_axioms'])
need(allowed == {'propext', 'Quot.sound', 'Classical.choice'}, 'permitted list')
need(len(config) == 4 and len(names) == 3 and len(set(names)) == 3, 'configuration')
for p in files:
    text = p.read_text()
    need(text.startswith('module\n') and not p.is_symlink(), str(p))
    need(len(text.splitlines()) <= (1000 if p.name == 'Challenge.lean' else 10000), str(p))
    if p.name == 'Challenge.lean':
        need(p.stat().st_size <= 102400, 'statement size')
    else:
        need(not re.search(r'sorry|admit|axiom|native_decide|unsafe|implemented_by',text), str(p))

def check(p):
    mod = '.'.join(p.with_suffix('').parts)
    path = Path('.lake/build/lib/lean') / p.with_suffix('.olean')
    need(path.is_file(), str(path))
    result = run(['leanchecker',mod])
    need(result.returncode == 0, f'{mod} exit {result.returncode} {result.stdout}')
    return 'PASS leanchecker ' + mod

def audit():
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/'Print.lean'
        path.write_text('module\nimport Solution\n' + ''.join('#print axioms '+t+'\n' for t in names))
        result = run(['lean',str(path)])
        print(result.stdout, end='', flush=True)
        need(result.returncode == 0, 'dependency audit failed')
        for t in names:
            match = re.search(re.escape(t)+r"' depends on axioms:\s*\[([^\]]+)\]",result.stdout)
            need(match and set(re.split(r',\s*',match[1].strip())) == allowed, t)
        print(f'PASS dependency lists {len(names)}/{len(names)}',flush=True)

def mutations():
    # Run a successful unmodified control for each source. Temporary inputs
    # are never imported by Solution and are discarded after the test.
    with tempfile.TemporaryDirectory() as tmp:
        for src, cases in [
            ('Leinster/Data1.lean', [('150, 77773878','150, 77773879'),('150, 77773878','151, 77773878')]),
            ('Solution.lean', [('150 77773878','150 77773879'),('38886939 150','38886941 150'),
                 ('card Slot = 37','card Slot = 38'),('1044435 2 2401','1044435 2 2400')]),
            ('Leinster/Separate.lean',[('653, 562, 919, 828','653, 653, 919, 828')])]:
            s = Path(src).read_text()
            p = Path(tmp)/'Trial.lean'
            p.write_text(s)
            good = run(['lean',str(p)])
            need(good.returncode == 0,good.stdout)
            print('PASS control',src,flush=True)
            for old, new in cases:
                need(old in s,old)
                p.write_text(s.replace(old,new,1))
                bad = run(['lean',str(p)])
                need(bad.returncode == 1 and 'error' in bad.stdout and
                     not re.search('unknown module|timeout|stack overflow|unknown identifier|out of memory',
                                   bad.stdout, re.I),bad.stdout)
                print(f'PASS rejected {src} [{old}] changed to [{new}]')
                print(bad.stdout.replace(str(p),'Trial.lean').strip()[:850],flush=True)
        print('PASS rejected 7/7 mutations',flush=True)

if __name__ == '__main__':
    import sys
    mode = sys.argv[1] if len(sys.argv) > 1 else 'all'
    need(mode in ['all','audit','replay','tamper'], 'unknown mode')
    if mode in ['audit','all']:
        audit()
    if mode in ['replay','all']:
        with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.getenv('REPLAY_JOBS','2'))) as pool:
            for msg in pool.map(check, files):
                print(msg,flush=True)
        print(f'PASS replay {len(files)}/{len(files)}',flush=True)
    if mode in ['tamper','all']:
        mutations()
