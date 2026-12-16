# Standalone Chinese PDF generator: embedded fonts with selectable vector formulae.
import os, re, math, unicodedata, pathlib, sys
os.environ["MPLCONFIGDIR"]=os.path.abspath("mpl")
from fontTools.ttLib import TTFont
from fontTools.pens.ttGlyphPen import TTGlyphPen
from fontTools.pens.cu2quPen import Cu2QuPen
from fontTools.fontBuilder import FontBuilder
from matplotlib import rcParams
from matplotlib.mathtext import MathTextParser
from matplotlib.font_manager import FontProperties
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont as RFont
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from functools import lru_cache
C1='0a7d702ba75db81ba09de7600adeefcd637588c1'
OPEN='https://github.com/openai/math/blob/'+C1+'/lean/'
BASE=OPEN+'OAI/NumberTheory/Transcendence/'
script=pathlib.Path("content.py").read_text()
def embed(weight,key):
    fname='NotoSC'+weight+'.ttf'
    src=TTFont('/usr/share/fonts/opentype/noto/NotoSansCJK-'+weight+'.ttc',fontNumber=2,lazy=True)
    cmap=src.getBestCmap()
    # Retain only displayed characters.  Convert cubic outlines into embedded quadratic outlines.
    chars=sorted(set(map(ord,script+pathlib.Path("makepdf.py").read_text())))
    chars=[x for x in chars if x in cmap]
    glyphs=src.getGlyphSet()
    pick={'.notdef':'.notdef'}; C={}
    for c in chars:
        name="uni%04X"%c
        pick[name]=cmap[c]
        C[c]=name
    T={};metrics={}
    for name,orig in pick.items():
        pen=TTGlyphPen(None)
        glyphs[orig].draw(Cu2QuPen(pen,0.8,reverse_direction=True))
        T[name]=pen.glyph()
        metrics[name]=src['hmtx'][orig]
    b=FontBuilder(src['head'].unitsPerEm,isTTF=True)
    b.setupGlyphOrder(list(pick));b.setupCharacterMap(C)
    b.setupGlyf(T);b.setupHorizontalMetrics(metrics)
    b.setupHorizontalHeader(ascent=880,descent=-120)
    b.setupNameTable({'familyName':'ResearchSC','styleName':weight,'psName':'ResearchSC-'+weight, 'fullName':'ResearchSC '+weight})
    b.setupOS2(sTypoAscender=880,sTypoDescender=-120,usWinAscent=1050,usWinDescent=300)
    b.setupPost(); b.setupMaxp();b.save(fname)
    pdfmetrics.registerFont(RFont(key,fname))
    src.close()
embed('Regular','zh');embed('Bold','zb')
rcParams['mathtext.fontset']='stix'
rcParams['mathtext.default']='it'
parser=MathTextParser('path')
@lru_cache(maxsize=None)
def formula(s,size):
    a=parser.parse('$'+s+'$',dpi=72,prop=FontProperties(size=size))
    return a
registered={}
W,H=A4
M=49;BW=W-2*M
out=canvas.Canvas('Hurwitz-Rank-ZH.pdf', pagesize=A4,pageCompression=1)
out.setTitle('两个特殊函数猜想的推导与乘积秩公式')
out.setSubject('基于公开的算术张量几何周期结果；研究稿，未独立复编上游 Lean 证明')
out.setAuthor('数学研究稿 · 2026-12-16')
ink="#15293A"; muted="#4B6074"; accent="#006D67"; thin="#D2E1E0"; lite="#EBF5F3"; warm="#88501D"
def tx(x,y,s,size,font='zh',color=ink):
    out.setFillColor(HexColor(color));out.setFont(font,size);out.drawString(x,y,str(s))
def rule(x,y,w,color=thin):
    out.setStrokeColor(HexColor(color));out.setLineWidth(0.7);out.line(x,y,x+w,y)
def rect(x,y,w,h,color):
    out.setFillColor(HexColor(color));out.rect(x,y,w,h,fill=1,stroke=0)
def drawmath(x,y,s,size,col=ink):
    a=formula(s,size)
    out.setFillColor(HexColor(col))
    for f,fs,ch,dx,dy in a.glyphs:
        fpath=f.fname
        if fpath not in registered:
            name="mt"+str(len(registered))
            pdfmetrics.registerFont(RFont(name,fpath))
            registered[fpath]=name
        name=registered[fpath]
        out.setFont(name,float(fs))
        out.drawString(float(x+dx),float(y+dy),chr(ch))
    for xx,yy,ww,hh in a.rects:rect(x+float(xx),y+float(yy),float(ww),float(hh),col)
def toks(s,size,font):
    lst=[]
    for i,chunk in enumerate(s.split('$')):
        if i%2:
            a=formula(chunk,size*1.10)
            lst.append((1,chunk,float(a.width)+2))
        else:
            for token in re.findall(r"[A-Za-z0-9][A-Za-z0-9_./'’\-]*|.",chunk):
                lst.append((0,token,pdfmetrics.stringWidth(token,font,size)))
    return lst
def wrap(s,size,font,width):
    row=[];rows=[];space=0
    for item in toks(s,size,font):
        typ,t,w=item
        if row and space+w>width and t not in "。，、；：？！)]）”":
            while row and row[-1][1] in "（「《“[(":
                x=row.pop()
                rows.append(row);row=[x];space=x[2];break
            else:
                rows.append(row);row=[];space=0
        if row or t!=" ":row.append(item);space+=w
    if row:rows.append(row)
    return rows
def p(s,size=11.2,lead=19.5,after=9.0,color=ink,font='zh',inset=0):
    global Y
    if not inset: size*=1.055;lead*=1.09
    rows=wrap(s,size,font,BW-2*inset-8)
    for row in rows:
        X=M+inset
        Y-=lead
        for typ,t,w in row:
            if typ:drawmath(X+1,Y,t,size*1.10,color)
            else:tx(X,Y,t,size,font,color)
            X+=w
        depth=max([formula(t,size*1.10).depth for typ,t,w in row if typ]+[0]);Y-=max(0,depth-5)
        if X>W-M+8:print('Wide line:',round(X-W+M,1),s[:30])
    Y-=after
def eq(s,size=15,after=10,col=ink,highlight=False):
    global Y
    a=formula(s,size)
    while a.width>BW-22:
        size-=0.25;a=formula(s,size)
    if size<11:print('Formula shrunk:',s)
    if highlight:
        h=a.height+23
        rect(M,Y-h-2,BW,h,lite)
        rect(M,Y-h-2,2,h,accent)
        dy=Y-13-a.height+a.depth
        drawmath((W-a.width)/2,dy,s,size,col)
        Y-=h+after+2
    else:
        Y-=a.height-a.depth+6
        drawmath((W-a.width)/2,Y,s,size,col)
        Y-=a.depth+after
def sec(s):
    global Y
    Y-=21;tx(M,Y,s,13.3,'zb',accent);Y-=3
def note(s):
    global Y
    h=17*len(wrap(s,10.1,'zh',BW-28))+21
    rect(M,Y-h,BW,h,lite);rect(M,Y-h,2,h,accent)
    Y-=6;p(s,10.1,17,10,color=ink,inset=14);Y-=10
def link(label,url,descr=""):
    global Y
    Y-=19
    tx(M,Y,label,10.4,'zb',accent)
    l=pdfmetrics.stringWidth(label,'zb',10.4)
    out.linkURL(url,(M,Y-3,M+l,Y+10.9),relative=0,thickness=0)
    if descr:tx(M+8+l,Y,descr,10.0,'zh',muted)
    Y-=5
def page(num,title,tag):
    global Y
    if num>1:
        print("Page",num-1,"bottom",round(Y,1));out.showPage()
    tx(M,H-37,'数 论  2026  /  特殊值与周期',9.3,'zb',accent)
    tx(W-M-pdfmetrics.stringWidth(tag,'zh',9.3),H-37,tag,9.3,'zh',muted)
    rule(M,H-49,BW)
    tx(M,H-86,title,22.0,'zb',ink)
    rule(M,50,BW)
    tx(M,31,'研究稿  ·  2026.12.16     |     基于已公开的算术张量几何周期结果',8.6,'zh',muted)
    tx(W-M-30,31,f"{num:02d} / 08",8.6,'zb',accent)
    Y=H-101
def save():
    print("Page",8,"bottom",round(Y,1));out.save()
exec(compile(script,"content.py","exec"))
