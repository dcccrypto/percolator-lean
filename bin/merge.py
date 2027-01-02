"""merge.py OUT: engine and front end as one file"""
import re,sys,os
B=os.path.dirname(os.path.abspath(__file__));e=open(B+'/mend4.py').read();c=open(B+'/mendcli.py').read()
e=e[e.index('TK=re.compile'):e.index('def main():')].rstrip()+'\n'
a=c.index('#ENGINE');z=c.index('#END')+5;c=c.replace('import argparse,collections,concurrent.futures,json,os,re,subprocess,sys,time','import argparse,collections,concurrent.futures,difflib,heapq,json,os,re,subprocess,sys,time')
a=c.index('#ENGINE');z=c.index('#END')+5;open(sys.argv[1],'w').write(c[:a]+e+c[z:])
