import re,sys
n,h,o=sys.argv[1:]; s=open(o).read(); f=sorted(set(re.findall(r'^test (\w+) \.\.\. FAILED',s,re.M)))
ok=len(re.findall(r'^test \w+ \.\.\. (?:ok|FAILED)',s,re.M))
out=[]
for t in f:
    m=re.search(r"thread '%s'[^\n]*panicked at ([^\n]*)\n([^\n]*)(?:\n\s*(left: [^\n]*))?"%t,s); out.append('%s {%s%s}'%(t,m.group(2)[:110] if m else '?', ' '+m.group(3)[:60] if m and m.group(3) else ''))
print(n,'killed by '+' ; '.join(out) if f else 'survived','sha256',h,'tests run',ok)
