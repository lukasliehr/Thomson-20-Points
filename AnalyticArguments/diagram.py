"""Generate the manuscript figure from the coordinates of Section 2, using the standard library."""
from itertools import combinations
from math import acos, cos, sin, sqrt, pi, radians
from pathlib import Path

A, B, C = .6934858852542113, .5422222757303874, .8192365638199402
phi = acos(C)
points = [(0,0,1),(0,0,-1)]
orbits = [0,0]
for z,offset,t in [(A,pi/3,1),(-A,pi/3,1),(B,0,2),(-B,0,2),(0,phi,3),(0,-phi,3)]:
    for j in range(3):
        q = offset + 2*pi*j/3
        points.append((sqrt(1-z*z)*cos(q),sqrt(1-z*z)*sin(q),z))
        orbits.append(t)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

contacts = [(i,j) for i,j in combinations(range(20),2) if dot(points[i],points[j])>=.425]
assert len(contacts)==51
colors = ['#192e50','#b14d2c','#007667','#705b9c']
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1040" height="396" viewBox="0 0 1040 396">',
       '<title>Twenty points, 51 contacts and four vertex orbits</title>',
       '<rect width="1040" height="396" fill="#ffffff"/>']
def label(x,y,s,size=17,weight=400,col='#254057',anchor='start'):
    svg.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-family="DejaVu Sans, Arial, sans-serif" font-size="{size}" font-weight="{weight}" fill="{col}">{s}</text>')

def dotmark(x,y,t,r=7,faint=False):
    svg.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{colors[t]}" stroke="#fff" stroke-width="1.8" opacity="{.54 if faint else 1}"/>')

def line(x,y,end,height,col='#d7e2e4'):
    svg.append(f'<path d="M{x},{y} L{end},{height}" stroke="{col}" stroke-width="1.4"/>')

angle,tilt = radians(16),radians(22)
def project(p):
    x,y,z = p
    a = x*cos(angle)+y*sin(angle)
    b = y*cos(angle)-x*sin(angle)
    return 183+162*b,211-162*(z*cos(tilt)-a*sin(tilt)),a*cos(tilt)+z*sin(tilt)
label(183,22,'Contact graph',19,700,anchor='middle')
svg.append('<circle cx="183" cy="211" r="162" fill="#f3f8f8" stroke="#a3bdc3" stroke-width="1.4"/>')
for front in (False,True):
    for i,j in contacts:
        path = []
        for k in range(101):
            z = [(100-k)*a+k*b for a,b in zip(points[i],points[j])]
            x,y,d = project([v/sqrt(dot(z,z)) for v in z])
            if (d>=0)==front:
                path.append(f'{x:.2f},{y:.2f}')
        if len(path)>1:
            color,width = ('#48687d',2.2) if front else ('#b9cbcf',1.45)
            svg.append(f'<polyline points="{" ".join(path)}" stroke="{color}" stroke-width="{width}" fill="none"/>')
    for p,t in zip(points,orbits):
        x,y,d = project(p)
        if (d>=0)==front:dotmark(x,y,t,8 if front else 6.8,not front)

line(383,37,383,374)
label(420,22,'Heights and longitudes',19,700)
x0,step=535,1.26
for j in range(4):
    x=x0+j*120*step
    line(x,53,x,353)
    label(x,378,f'{120*j}°',15,anchor='middle')
for t,z,s,offsets in [(0,1,'+1',[]),(1,A,'+A',[60]),(2,B,'+B',[0]),
                         (3,0,'0',[-phi*180/pi,phi*180/pi]),(2,-B,'−B',[0]),
                         (1,-A,'−A',[60]),(0,-1,'−1',[])]:
    y=205-150*z
    label(483,round(y+6,3),s,17,600,colors[t],'end')
    if t:
        line(x0,y,x0+360*step,y)
        for offset in offsets:
            for j in range(3):
                dotmark(x0+step*((offset+120*j)%360),y,t,7.8)
    else:
        dotmark(x0,y,0,7.8)
        label(x0+19,y+5,'North pole' if z>0 else 'South pole',15)
svg.append('</svg>')
Path(__file__).with_name('configuration.svg').write_text('\n'.join(svg)+'\n')
