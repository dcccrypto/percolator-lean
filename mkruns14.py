"""mkruns14.py : the public launch pair (Core baf7946f + controller c31 def58ba8): the 888 runs of part 3 on it, same names (a30_ d30_ z30_ -> a31_ ..), harness of part 4 with its new options off."""
import re, subprocess
L = [l.strip() for l in subprocess.run(['git', 'show', '5588ce525:runs.txt'], capture_output=True, text=True).stdout.splitlines() if l.strip()]; R = []
for l in L:
    if re.match(r'[adz]26_', l): continue
    R.append(re.sub(r'^([adz])30_', r'\g<1>31_', l).replace('HEAD=c30', 'HEAD=c31').replace('TREE=companions30', 'TREE=companions31').replace('ELFS=elfs30', 'ELFS=elfs31'))
assert len(R) == 888 and all('HEAD=c31' in l and 'elfs31' in l for l in R); open('runs.txt', 'w').write('\n'.join(R) + '\n'); print(len(R))
