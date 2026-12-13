"""Render the editable manuscript with ReportLab and DejaVu fonts.
Python 3.11+, reportlab 4.4.9. Set SIX_FONT_DIR for an alternate font path.
The PDF is an exposition. The mathematics is checked by the separate proof.
"""
import re, os, html, sys
from pathlib import Path
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
from reportlab.lib.enums import TA_CENTER,TA_JUSTIFY,TA_LEFT
D=Path(__file__).resolve().parent
fonts=Path(os.environ.get('SIX_FONT_DIR','/usr/share/fonts/truetype/dejavu'))
for key,f in [('Body','Serif'),('Bold','Serif-Bold'),('UI','Sans'),('Head','Sans-Bold'),('Code','SansMono')]:
 pdfmetrics.registerFont(TTFont(key,str(fonts/('DejaVu'+f+'.ttf'))))
pdfmetrics.registerFontFamily('Body',normal='Body',bold='Bold')
W,H=612,842
L=62
R=W-L
T=R-L
INK='#182331'
TEXT='#212C39'
BLUE='#164665'
GREEN='#086858'
MUTED='#475C6D'
FAINT='#E6F3F0'
LINE='#BFD3D4'
SILK='#F0F4F7'
src=(D/'manuscript.md').read_text('utf8')
pages=[p.strip().split('\n\n') for p in src.split('<!-- page -->')]
title=pages[0][0][2:]
def rgb(x):return HexColor(x)
path=Path(sys.argv[1]) if len(sys.argv)>1 else D/'six-roots.pdf'
pdf=Canvas(str(path),pagesize=(W,H),pageCompression=1)
pdf.setAuthor('Jeremy Lawrence')
pdf.setTitle(title)
pdf.setCreator('Jeremy Lawrence with OpenAI Codex and ReportLab')
pdf.setSubject('A Lean-verified six-reference coloring theorem at order 25')
pdf.setKeywords('Erdős 23, triangle-free, six references, bipartization, Lean')
def text(x,y,s,font='UI',sz=9,col=TEXT,align=0):
 pdf.setFillColor(rgb(col))
 pdf.setFont(font,sz)
 w=pdfmetrics.stringWidth(s,font,sz)
 assert 6<=x-align*w and x+(1-align)*w<=W-6,(x,w,s)
 pdf.drawString(x-align*w,y,s)
def box(x,y,w,h,col):
 pdf.setFillColor(rgb(col));pdf.rect(x,y,w,h,stroke=0,fill=1)
def rule(y,col=LINE,w=.6,x=L,z=R):
 pdf.setLineWidth(w);pdf.setStrokeColor(rgb(col));pdf.line(x,y,z,y)
def renderText(s,sz):
 s=html.escape(s)
 s=re.sub(r'\*\*(.*?)\*\*',r'<b>\1</b>',s)
 s=re.sub(r'`(.*?)`',rf'<font name="Code" color="{BLUE}" size="{sz*.91:.2f}">\1</font>',s)
 out=[]
 for a in s:
    if ord(a)>126 and ord(a) not in pdfmetrics.getFont('Body').face.charWidths:
        assert ord(a) in pdfmetrics.getFont('UI').face.charWidths,a
        out.append(f'<font name="UI">{a}</font>')
    else:out.append(a)
 return ''.join(out)
def para(s,sz=11,lead=15,font='Body',col=TEXT,width=T,just=TA_JUSTIFY):
 p=Paragraph(renderText(s,sz),ParagraphStyle('p',fontName=font,fontSize=sz,leading=lead,textColor=rgb(col),alignment=just,spaceShrinkage=0.0,splitLongWords=0,allowWidows=0))
 _,h=p.wrap(width,10000)
 if hasattr(p,'blPara') and p.blPara.kind==1:
    for line in p.blPara.lines:assert line.extraSpace>=-7, (s[:55],line.extraSpace)
 return p,h
def fig(y,draw):
 h=143
 if draw:
    box(L,y-h+6,T,h-6,SILK)
    text(L+18,y-20,'SIX RETAINED BITS','Head',8,BLUE)
    text(L+279,y-20,'SEVENTH','Head',8,BLUE)
    text(R-85,y-20,'COLOR','Head',8,BLUE)
    for i,b in enumerate([0,1]):
        z=y-42-27*i
        text(L+18,z-3,'xy'[i],'Bold',12,INK)
        for j,m in enumerate([1,0,1,0,0,1,b]):
            xx=L+58+j*33+(44 if j==6 else 0)
            box(xx-11,z-9,22,19,'#C5E0DA' if j<6 else '#FBEBD7')
            text(xx,z-3,str(m),'Code',11,INK,.5)
        text(R-65,z-3,str(1-b),'Head',11,INK,.5)
    rule(y-90,LINE,.6,L+18,R-18)
    text(L+18,y-107,'Figure 1.  An exterior conflict','Head',9.4,GREEN)
    text(L+18,y-123,'The last bit separates x and y. Their retained masks agree, so opposite colors incur a penalty.','UI',9,INK)
 return y-h
def flow(n,items,factor,draw):
 fs=10.95*factor; ld=15.55*factor; gap=8.8*factor
 y=H-70
 if n==1:
    if draw:
        text(L,y-4,'COMBINATORICS     /     FORMAL PROOF','Head',9.2,GREEN)
        text(L,y-45,'Six references suffice for cuts','Bold',26,INK)
        text(L,y-78,'in triangle-free graphs on 25 vertices','Bold',22.3,INK)
        text(L,y-112,items[1],'Head',12,BLUE)
        text(R,y-112,items[2],'UI',10,MUTED,1)
        rule(y-130)
    y-=141
    items=items[3:]
 for block in items:
    s=block.strip()
    if not s:continue
    if s=='<!-- mask-figure -->':
        y=fig(y,draw)-gap
        continue
    if s.startswith('## '):
        heading=s[3:]
        number,desc=heading.split('. ',1)
        ts=min(21.2, (T-44)*21/pdfmetrics.stringWidth(desc,'Bold',21))
        if draw:
            pdf.bookmarkPage('section'+number)
            pdf.addOutlineEntry(heading,'section'+number)
            text(L,y-18,number.zfill(2),'Head',14.2,GREEN)
            text(L+38,y-18,desc,'Bold',ts,INK)
        y-=32*factor
        continue
    if s.startswith('### '):
        if draw:text(L,y-12,s[4:],'Head',12.25*factor,GREEN)
        y-=22.5*factor
        continue
    if s.startswith('> '):
        eq,_,number=s[2:].partition(' | ')
        size=min(12.3*factor,(T-65)/pdfmetrics.stringWidth(eq,'Body',1))
        if draw:
            text(W/2,y-14,eq,'Body',size,BLUE,.5)
            if number:text(R,y-13,'('+number+')','UI',9.4,MUTED,1)
        y-=28*factor
        continue
    if s.startswith('! '):
        p,h=para(s[2:],fs,ld,'Body',INK,T-32,TA_LEFT)
        y-=h+22*factor
        if draw:
            box(L,y,T,h+22*factor,FAINT);box(L,y,2.5,h+22*factor,GREEN)
            p.drawOn(pdf,L+16,y+12*factor)
        y-=gap+1
        continue
    if s.startswith('- '):
        for line in s.splitlines():
            p,h=para(line[2:],fs-.15,ld,'Body',TEXT,T-22,TA_LEFT)
            if draw:
                box(L+5,y-9,4,4,GREEN)
                p.drawOn(pdf,L+20,y-h)
            y-=h+gap*.8
        continue
    if s.startswith('| '):
        rows=[[k.strip() for k in r.strip('| ').split(' | ')] for r in s.splitlines()]
        a=[.0,.55] if len(rows[0])==2 else [0,.38,.67]
        if n==10:a=[0,.76]
        rh=22*factor
        for j,row in enumerate(rows):
            if draw:box(L,y-rh,T,rh,BLUE if j==0 else (SILK if j%2 else '#FCFDFD'))
            for z,word in enumerate(row):
                face='Head' if not j else ('Code' if n==11 and z==1 else 'UI')
                area=T*((a+[1])[z+1]-a[z])-18
                size=min(9.9*factor,area/pdfmetrics.stringWidth(word,face,1))
                assert size>=7.8,(n,size,word)
                if draw:text(L+9+a[z]*T,y-.675*rh,word,face,size,'#FFFFFF' if j==0 else INK)
            y-=rh
        if draw:rule(y)
        y-=gap*1.5
        continue
    if s.startswith('['):
        links=re.findall(r'<(https?://[^>]+)>',s)
        content=html.escape(s.split(' <')[0])
        if len(links)==1:
            start,rest=content.split(' ',1)
            content=f'{start} <link href="{links[0]}" color="{BLUE}">{rest}</link>'
        else:
            for url in links:
                tag='#'+url.split('/')[-1]
                content=content.replace(tag,f'<link href="{url}" color="{GREEN}">{tag}</link>')
        p=Paragraph(content,ParagraphStyle('r',fontName='UI',fontSize=9.4*factor,leading=13*factor,textColor=rgb(TEXT),leftIndent=17,firstLineIndent=-17))
        h=p.wrap(T,1000)[1]
        if draw:p.drawOn(pdf,L,y-h)
        y-=h+5*factor
        continue
    p,h=para(s,fs,ld)
    if draw:p.drawOn(pdf,L,y-h)
    y-=h+gap
 return y
for i,blocks in enumerate(pages,1):
 f=1.045
 while flow(i,blocks,f,False)<58 and f>.86:f-=.005
 end=flow(i,blocks,f,True)
 print(i,round(f,3),round(end,1))
 assert end>=54,(i,end)
 rule(48)
 text(L,30,'JEREMY LAWRENCE','Head',8,BLUE)
 text(W/2,30,'SIX REFERENCES   /   ORDER 25','UI',8,MUTED,.5)
 text(R,30,f'{i}   /   {len(pages)}','Head',8,BLUE,1)
 if i!=1:
    text(L,H-35,'SIX REFERENCES SUFFICE','Head',8,BLUE)
    text(R,H-35,'ERDŐS PROBLEM 23    ·    DECEMBER 2026','UI',8,MUTED,1)
    rule(H-45)
 pdf.showPage()
pdf.save()
