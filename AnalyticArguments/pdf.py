"""Typeset PROOF.md. Requires Pandoc, Typst, pypdf and ReportLab as detailed in VERIFY.md."""
import io
import os
from pathlib import Path
import re
import subprocess
import typst
from reportlab.pdfgen import canvas
from reportlab.lib import colors
from pypdf import PdfReader, PdfWriter

here = Path(__file__).resolve().parent
os.chdir(here)
source = Path('PROOF.md').read_text()
tick = chr(96)
source = re.sub(tick*3 + r'math\n(.*?)\n' + tick*3, lambda m:'$$\n'+m[1]+'\n$$',source,flags=re.S)
source = source.replace('$'+tick,'$').replace(tick+'$','$')
source = re.sub(r'\n+\$\$\n(.*?)\n\$\$\n+',lambda m:'\n$$\n'+m[1]+'\n$$\n', source,flags=re.S)
source = source.replace('$\n| ','$\n\n| ')
source = source.replace(r'\lt ','<').replace(r'\gt ', '>')
pandoc = os.getenv('PANDOC','pandoc')
result = subprocess.run([pandoc,'-f','markdown','-t','typst','--wrap=none','--fail-if-warnings'],
                        input=source,capture_output=True,text=True)
if result.returncode:
    raise RuntimeError(result.stderr)
body = result.stdout.replace(' sect ', ' ∩ ')
prefix = r'''#set document(title: "The Thomson problem for twenty points")
#set page(paper:"a4",margin:(x:20mm,top:21mm,bottom:21mm))
#set text(size:10.65pt,font:"Libertinus Serif",lang:"en",fill:rgb("#152737"))
#set par(justify:true,leading:0.60em,spacing:0.98em)
#set math.equation(numbering:none)
#show math.equation.where(block:true): set block(above:0.78em, below:0.78em)
#show heading.where(level:1): set text(size:23pt,weight:"bold",fill:rgb("#123752"))
#show heading.where(level:2): set text(size:16pt,weight:"bold",fill:rgb("#123752"))
#show heading.where(level:2): set block(above:1.55em,below:0.8em,sticky:true)
#show heading.where(level:3): set text(size:12.3pt,weight:"bold",fill:rgb("#096767"))
#show heading.where(level:3): set block(above:1.05em,below:0.58em,sticky:true)
#show link: set text(fill:rgb("#006a77"))
#show raw: set text(size:0.84em,fill:rgb("#105363"))
#show table: set text(size:9.55pt)
#show table: set par(justify:false)
#set table(inset:(x:4pt,y:3.3pt),stroke:(x:none,y:0.4pt+rgb("#b4c9cf")),fill:(x,y)=>if y==0{rgb("#dcebee")}else if calc.odd(y){rgb("#f3f7f8")}else{white})
#show table.cell.where(y:0): set text(weight:"bold",fill:rgb("#113550"))
#set figure(gap:0.2em)
'''
body = body.replace('table.hline(),','')
widths = iter(['25,35,40','59,41','16,23,61','48,30,22','50,50','46,18,36','22,26,52','48,26,26','64,36','23,62,15','13,13,28,16,16,14','34,11,11,11,11,11,11','17,15,15,19,15,19','14,26,17,25,18','34,33,33','18,19,23,40','14,46,40'])
def column(m):
    items=next(widths).split(',')
    assert sum(map(int,items))==100
    return 'columns: ('+', '.join(x+'%' for x in items)+'),'
body = re.sub(r'columns: (?:\([^)]+\)|\d+),',column,body)
assert next(widths,None) is None
front,content = body.split('== 1. ',1)
front = front.replace('#strong[A computer-assisted proof of global optimality and uniqueness]',
  '#text(size:13pt,fill:rgb("#096767"))[A computer-assisted proof of global optimality and uniqueness]')
body = ('#set text(size:11.2pt)\n'+front+
        '\n#v(1fr)\n#image("configuration.svg", width:100%)\n#v(4pt)\n'
        '#text(size:9pt,fill:rgb("#446579"))[The 51 contact arcs and the four vertex orbits. Lighter arcs lie on the far side of the sphere.]\n'
        '#pagebreak()\n#set text(size:10.65pt)\n== 1. '+content)
body = re.sub(r'^<[^>]+>\n','',body,flags=re.M)
try:
    raw = typst.compile((prefix+body).encode(),root=str(here))
except typst.TypstError as error:
    raise RuntimeError(error.diagnostic) from error
reader = PdfReader(io.BytesIO(raw))
writer = PdfWriter()
writer.append(reader)
buf = io.BytesIO()
c = canvas.Canvas(buf,pagesize=(595.276,841.89),invariant=True)
for i,page in enumerate(reader.pages,1):
    w,h = float(page.mediabox.width),float(page.mediabox.height)
    c.setPageSize((w,h))
    c.setLineWidth(.5)
    c.setStrokeColor(colors.HexColor('#b1c8cc'))
    c.line(56.7,h-43,w-56.7,h-43)
    c.line(56.7,43,w-56.7,43)
    c.setStrokeColor(colors.HexColor('#137679'))
    c.setLineWidth(1.7)
    c.line(56.7,h-43,87,h-43)
    c.setFillColor(colors.HexColor('#123d53'))
    c.setFont('Helvetica-Bold',8.4)
    c.drawString(56.7,h-35,'THOMSON PROBLEM     /     20 POINTS')
    c.setFillColor(colors.HexColor('#227175'))
    c.setFont('Helvetica',8.4)
    c.drawRightString(w-56.7,h-35,'Computer-assisted proof')
    c.setFillColor(colors.HexColor('#416075'))
    c.setFont('Helvetica',8.1)
    c.drawString(56.7,29,'Global optimality and uniqueness')
    c.drawRightString(w-56.7,29,f'{i:02}   /   {len(reader.pages):02}')
    c.showPage()
c.save()
buf.seek(0)
overlay=PdfReader(buf)
for p,q in zip(writer.pages,overlay.pages,strict=True):
    p.merge_page(q)
    p.compress_content_streams()
writer.add_metadata({'/Title':'The Thomson problem for twenty points',
                     '/Subject':'A computer-assisted proof of global optimality and uniqueness'})
writer.write('Thomson20.pdf')
print('Thomson20.pdf',len(reader.pages),'pages')
