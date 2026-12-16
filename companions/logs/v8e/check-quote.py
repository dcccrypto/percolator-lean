# v8e: the spec's quoted window_path must equal the Lean source signature byte for byte, and list every h* binder in its table.
import re,sys
spec=open(sys.argv[1]).read(); lean=open(sys.argv[2]).read()
q=re.search(r'```\n(theorem window_path.*?)\n```',spec,re.S).group(1)
src=re.search(r'(theorem window_path.*?≤ E1) := by',lean,re.S).group(1)
binders=re.findall(r'\((h\w+) :',src)
missing=[b for b in binders if f'`{b}`' not in spec]
print('quote == source:',q==src); print('binders:',binders); print('missing from spec table:',missing)
sys.exit(0 if q==src and not missing else 1)
