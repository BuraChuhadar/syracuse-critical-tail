"""Render the lower endpoints from evaluate.py with ReportLab 4."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from pathlib import Path
import subprocess,sys,re
root=Path(__file__).resolve().parent
out=subprocess.check_output([sys.executable,'-B',str(root/'evaluate.py')],
    input=(root/'moments.txt').read_bytes()).decode()
data=[float(x) for x in re.findall(r'full-Haar lower-bound expression \[([0-9.]+),',out)]
assert len(data)==16 and abs(data[-1]-.547590675)<1e-10
c=canvas.Canvas(str(root.parent/'levels.pdf'),pagesize=(432,139),invariant=1)
c.setTitle("Lower bounds from finite projections")
ink,blue,grey,light=map(HexColor,['#122f44','#136967','#4B6376','#dbe3e6'])
def label(x,y,s,size=9,color=grey,font='Helvetica',align='left'):
    c.setFillColor(color); c.setFont(font,size)
    getattr(c,{'left':'drawString','center':'drawCentredString','right':'drawRightString'}[align])(x,y,s)
def line(x,y,u,v,width,col):
    c.setStrokeColor(col); c.setLineWidth(width); c.line(x,y,u,v)
X=lambda m:36+21.4*(m-2)
Y=lambda b:28+260*(b-.22)
label(1,126,'Lower bound for the full-Haar coefficient',10,ink,'Helvetica-Bold')
label(430,126,'Fractional moment of order 8/5',9,grey,align='right')
for y in [.25,.35,.45,.55]:
    line(31,Y(y),430,Y(y),.5,light)
    label(25,Y(y)-3,f'{y:.2f}',8.5,align='right')
for m,v in enumerate(data,2):
    if m>2:line(X(m-1),Y(data[m-3]),X(m),Y(v),1.7,blue)
    c.setFillColor(blue);c.circle(X(m),Y(v),2.3 if m!=17 else 3.3,fill=1,stroke=0)
    label(X(m),13,str(m),8.5,align='center')
label(367,Y(data[-1])-3,'0.54759',10,blue,'Helvetica-Bold')
label(429,13,'Level',8.5,align='right')
c.save()

