"""Edits alone, without Lean: is the true repair among them, and how far down the list?"""
import os,sys;sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)));import importlib;mend=importlib.import_module(os.environ.get('MENDER') or 'mend')
def offers(old,new,err,line,bad,pool=(),fresh=()):
    m=mend.Mender(None,[list(map(list,p)) for p in pool],1,1,fresh);i=old.index(line)+line.index(bad);sq=lambda x:''.join(x.split())
    for n,x in enumerate(m.edits(mend.tk(old),[dict(a=len(old[:i].encode()),b=len(old[:i+len(bad)].encode()),m=err)])):
        if sq(''.join(x))==sq(new): return n
M="Application type mismatch: The argument\n  %s\nhas type\n  A"
C=[("one more part in a pattern",(":= by\n  obtain ⟨R, there, less⟩ := f x\n  exact g less",":= by\n  obtain ⟨R, there, less, _⟩ := f x\n  exact g less",M%"less","g less","less")),
("one more name in a case line",("| @vote x e F proposal _ now =>\n    exact h now","| @vote x e F _ proposal _ now =>\n    exact h now","Type mismatch\n  now\nhas type","exact h now","now")),
("one name less in a fun",(":= fun a b c => h b",":= fun a c => h b"[:0] or ":= fun b c => h b","Type mismatch","h b","h b")),
("a new hypothesis handed on",(":= fixed_same (only k out)",":= fixed_same hR (only k out)",M%"only k out","(only k out)","only k out",(),['hR'])),
("a missing field",(":= by\n  exact { a := h }",":= by\n  exact { a := h , tally := by first | assumption | rfl | omega | simp_all | exact? }","Fields missing: `tally`","{ a := h }","{ a := h }")),
("a projection",(":= by\n  exact step h",":= by\n  exact step h.1",M%"h","step h","h")),
("the sides of an or",(":= by\n  have e : (p == 0 || k == V) = true := q\n  exact e",":= by\n  have e : (k == V || p == 0) = true := q\n  exact e",M%"e","exact e","e")),
("two parts of a pattern swapped",(":= by\n  obtain ⟨a, h1, h2, b⟩ := f\n  exact g h1",":= by\n  obtain ⟨a, h2, h1, b⟩ := f\n  exact g h1",M%"h1","g h1","h1")),
("swapped where bound and where used",(":= by\n  rintro ⟨a, h1, h2⟩\n  exact ⟨a, p h1, p h2⟩",":= by\n  rintro ⟨a, h2, h1⟩\n  exact ⟨a, p h2, p h1⟩",M%"h1","p h1","h1")),
("one more name in intro",(":= by\n  intro a b\n  exact f b",":= by\n  intro a b _\n  exact f b"," mismatch","f b","b"))]
if os.environ.get('MENDER'): C+=[
("two lines change places",(":= by\n  refine ⟨p, ?_⟩\n  refine ⟨q _, ?_⟩\n  exact h",":= by\n  refine ⟨q _, ?_⟩\n  refine ⟨p, ?_⟩\n  exact h",M%"p","refine ⟨p","p")),
("two pairs of lines",(":= by\n  obtain ⟨_, h1, h⟩ := i h; have a := c h1\n  obtain ⟨s, h1, h⟩ := i h; cases h1\n  obtain ⟨_, h1, h⟩ := i h; have b := c h1\n  obtain ⟨r, h1, h⟩ := j h; cases h1\n  exact f a",":= by\n  obtain ⟨_, h1, h⟩ := i h; have b := c h1\n  obtain ⟨s, h1, h⟩ := i h; cases h1\n  obtain ⟨_, h1, h⟩ := i h; have a := c h1\n  obtain ⟨r, h1, h⟩ := j h; cases h1\n  exact f a",M%"a","exact f a","a")),
("one more argument",(":= by\n  have t : time = 1 := k\n  exact at_ seen h",":= by\n  have t : time = 1 := k\n  exact at_ (seen time) h","Application type mismatch: The argument\n  seen\nhas type\n  N → Q\nbut is expected","seen","seen")),
("two names used in the same way",(":= by\n  exact ⟨at_ 8 a (by d), at_ 8 b (by d)⟩",":= by\n  exact ⟨at_ 8 b (by d), at_ 8 a (by d)⟩","Expected type must not","at_ 8 a","a")),
("the same pair at two places at once",(":= by\n  constructor\n  · rintro ⟨l, d, a⟩\n    exact ⟨l, d, a⟩\n  · exact g ⟨l, d, a⟩",":= by\n  constructor\n  · rintro ⟨l, a, d⟩\n    exact ⟨l, d, a⟩\n  · exact g ⟨l, a, d⟩",M%"d","exact ⟨l, d","d"))]
bad=0
for n,a in C:
    r=offers(*a);bad+=r is None;print(f'{n:32}',r)
m=mend.Mender(None,[[[],['336'],['328'],[]]],1,1);x=''.join(m.apply_all(mend.tk("have all : p 336 := q\n  exact all 336"),0));print('a known number, everywhere',x=="have all : p 328 := q\n  exact all 328");bad+=x!="have all : p 328 := q\n  exact all 328"
if os.environ.get('MENDER'):
    T=mend.templates("if kind == PYTH then a else b","if secs kind then a else b");m=mend.Mender(None,[[[],['s.pyth'],['s.inSecs'],[]]],1,1,tpl=list(T));o=[''.join(x) for x in m.learned(mend.tk("exact f (d.kind == PYTH) n.pyth pyth"))]
    ok="exact f (secs d.kind) n.inSecs inSecs" in o and "exact f (secs d.kind) n.inSecs pyth" in o;print('a template and a field',ok);bad+=not ok
sys.exit(bad>0)
