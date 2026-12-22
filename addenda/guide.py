"""Generate the optional Spanish handout with ReportLab and local TrueType fonts.

Pass the directory containing Arial.ttf, Arial Bold.ttf, Georgia.ttf,
Georgia Bold.ttf and Arial Unicode.ttf as the first argument if needed.
"""
from pathlib import Path
import sys
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as fonts
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

folder = Path(sys.argv[1]) if len(sys.argv)>1 else Path("/System/Library/Fonts/Supplemental")
for alias, name in zip("ABGSU", ["Arial", "Arial Bold", "Georgia", "Georgia Bold", "Arial Unicode"]):
    fonts.registerFont(TTFont(alias, str(folder / (name+".ttf"))))

W, H = 610, 846
ink, soft, teal, clay, gold = "#152E40", "#425D6B", "#006E69", "#A5422C", "#BC7320"
cream, mint, peach, sand, faint = "#FFFEFA", "#D7F1E8", "#FAE3D8", "#F8ECCC", "#DAE3E4"
c = Canvas(str(Path(__file__).with_name("guia.pdf")), pagesize=(W, H), invariant=1)
c.setTitle("Erdős 644  /  Dos avances sobre transversales")
c.setAuthor("Fernando Moreno Ruiz")
c.setCreator("ReportLab")
c.setLineCap(1)


def box(x, y, w, h, color):
    c.setFillColor(HexColor(color))
    c.rect(x, H-y-h, w, h, stroke=0, fill=1)


def line(x, y, a, b, color, size=1):
    c.setLineWidth(size)
    c.setStrokeColor(HexColor(color))
    c.line(x, H-y, a, H-b)


def dot(x, y, r, color):
    c.setFillColor(HexColor(color))
    c.circle(x, H-y, r, stroke=0, fill=1)


def text(x, y, s, size=12, font="A", color=ink, align="left"):
    width = fonts.stringWidth(s, font, size)
    x -= {"left":0, "center":width/2, "right":width}[align]
    if x < 0 or x+width > W:
        raise ValueError((s, x, width))
    if any(ord(ch) not in fonts.getFont(font).face.charWidths for ch in s):
        raise ValueError((font,s))
    c.setFont(font, size)
    c.setFillColor(HexColor(color))
    c.drawString(x, H-y, s)


def para(x, y, w, s, size=12, dy=17, color=soft):
    current = ""
    for word in s.split():
        trial = (current+" "+word).strip()
        if fonts.stringWidth(trial, "A", size)>w:
            text(x, y, current, size, "A", color)
            current = word
            y += dy
        else:
            current = trial
    text(x, y, current, size, "A", color)
    return y


def page(n, title, lead, paper):
    box(0,0,W,H,cream)
    text(42,40,"ERDŐS   /   644",12,"B",teal)
    text(568,40,"GUÍA DE LECTURA     ·     0"+str(n)+" / 02",10,"B",soft,"right")
    line(42,54,568,54,ink,1)
    text(42,99,title,28,"S")
    para(43,128,518,lead,13,18,ink)
    line(42,785,568,785,faint)
    text(42,805,paper,10,"G",teal)
    text(568,805,"Fernando Moreno Ruiz    /    22 dic 2026",10,"A",soft,"right")
    text(42,824,"Resultado parcial   ·   Desarrollo y revisión con IA   ·   Sin arbitraje humano ni verificación formal",9,"A",soft)


page(1,"Cuándo conservar una arista",
     "Una transversal es un conjunto de puntos que toca todas las aristas. Su tamaño mínimo es τ. Si dos puntos bastan para tocar cualquier grupo de hasta siete aristas, ¿cuántos hacen falta para la familia entera?",
     "Two adaptive queries for seven-edge transversals")
box(42,188,526,70,ink)
text(58,212,"SI CADA ARISTA TIENE k PUNTOS Y EL TOTAL ES n ≤ 15k/8",10,"B",mint)
text(57,241,"τ ≤ ⌈0,787 k⌉ + 3",21,"U",cream)
text(551,240,"Los corchetes redondean hacia arriba.",11,"A",cream,"right")
text(42,292,"La decisión después de cada consulta",17,"S")
para(42,316,523,"Se fija una arista inicial, el ancla. Cada consulta pide una arista que evite ciertos puntos. La escala asigna 1.000 unidades a cada arista y completa el total hasta 1.875 con masa auxiliar.",12,16)
X = lambda x: 80+(x-287)*5.25
Y = lambda r: 539-r*1.82
for lo, hi, bottom, top, color, lab in [
        (287,301,0,60,sand,"B"),(287,301,60,88,peach,"C"),
        (301,361,0,88,mint,"A"),(361,375,0,28,peach,"C"),(361,375,28,88,sand,"B")]:
    box(X(lo),Y(top),X(hi)-X(lo),Y(bottom)-Y(top),color)
    text((X(lo)+X(hi))/2,(Y(top)+Y(bottom))/2+5,lab,16,"S",
         {"A":teal,"B":"#84500D","C":clay}[lab],"center")
for x in [287,301,361,375]:
    line(X(x),Y(0),X(x),Y(88),cream,1.8)
    text(X(x),556,str(x),10,"B",soft,"center")
for r in [0,28,60,88]:
    text(68,Y(r)+3,str(r),10,"B",soft,"right")
    line(73,Y(r),78,Y(r),soft,.6)
line(80,Y(60),X(301),Y(60),cream,1.8)
line(X(361),Y(28),X(375),Y(28),cream,1.8)
text(53,368,"r",11,"S",ink)
text(558,555,"x",11,"S",ink)
para(42,582,526,"x mide la masa fuera del ancla y de la primera respuesta a la vez. Si hace falta otra consulta, r mide cuántas de las 88 unidades libres del segundo complemento están dentro del ancla.",11,15)
for i,(code,color,desc) in enumerate([
        ("A",teal,"Entre 301 y 361 se conserva la primera respuesta. Bastan cinco consultas finales."),
        ("B","#84500D","Se sustituye la primera respuesta por la segunda y se hacen cinco consultas finales."),
        ("C",clay,"Se conservan ambas y se hacen cuatro consultas finales. La tabla cubre 24 extremos.")]):
    yy=629+i*28
    dot(54,yy-4,9,color)
    text(54,yy,code,10,"B",cream,"center")
    text(73,yy,desc,11.1,"A",ink)
para(42,719,526,"En la frontera entre A y otra región se usa A. Entre B y C se puede elegir B. En todos los casos quedan siete aristas. La prueba muestra que, si se superase la cota, ningún par de puntos podría tocarlas todas.",11.5,16)
c.showPage()
page(2,"El coste de los puntos exteriores",
     "Cada arista tiene a lo sumo k puntos. El núcleo reúne una arista A de tamaño a y un conjunto disjunto T de tamaño τ − 1 + c. Aquí τ es el tamaño mínimo de una transversal y c es un entero no negativo.",
     "A path bound for anchored almost-cores")
box(42,188,526,70,ink)
text(58,212,"CON LA MISMA CONDICIÓN SOBRE SIETE ARISTAS Y d + s ≤ a",10,"B",mint)
text(58,241,"τ ≤ 3a/4 + c/2 + 3(d + s)/4 + 5/4",19,"U",cream)
para(42,286,526,"Cada arista tiene a lo sumo d puntos fuera del núcleo, salvo los de grado bajo. Estos últimos se tratan por separado y su coste se mide con s. Si no hay excepciones, s vale cero. La nota precisa cómo calcularlo en los demás casos.",12,16)
text(42,359,"Seis consultas, dos caminos",17,"S")
coords=[(111,421),(246,421),(111,549),(246,549)]
def edge(i,j,col):
    line(*coords[i],*coords[j],col,4)
for i,j in [(0,1),(0,2),(1,3)]:
    edge(i,j,teal)
for i,j in [(0,3),(1,2),(2,3)]:
    edge(i,j,clay)
for i,(x,y) in enumerate(coords):
    dot(x,y,15,cream)
    dot(x,y,12,ink)
    text(x,y+4,str(i),12,"B",cream,"center")
for x,y,s,col in [(179,425,"01",teal),(111,489,"02",teal),(246,489,"13",teal),
                  (149,461,"03",clay),(207,461,"12",clay),(179,553,"23",clay)]:
    box(x-11,y-11,22,15,cream)
    text(x,y,s,11,"B",col,"center")
text(310,399,"01   /   02   /   13",14,"B",teal)
para(310,422,253,"Las tres consultas forman el camino 2–0–1–3. Basta que sus respuestas cumplan el límite d con el mismo reparto del núcleo.",11.8,16)
text(310,501,"03   /   12   /   23",14,"B",clay)
para(310,524,253,"Las tres últimas consultas reservan d + s puntos cada una. En la última se cierran dos estrellas a la vez.",11.8,16)
para(42,601,526,"Cada vértice representa una clase de A. Una estrella reúne las tres consultas que llegan al mismo vértice. Para completar la prueba basta impedir que un punto exterior esté en las tres respuestas de una estrella.",11.8,16)
line(42,657,568,657,faint)
text(42,684,"Un ejemplo con a = 24, d = 4 y c = s = 0",15,"S")
text(43,721,"30",25,"S",soft)
line(88,713,129,713,teal,1.8)
line(123,709,129,713,teal,1.8)
line(123,717,129,713,teal,1.8)
text(143,721,"21",25,"S",teal)
para(206,705,362,"La cota (13) de Plasma AI da 30. El reparto exacto en clases de 7, 7, 5 y 5 puntos permite bajar la cota a 21.",11.5,16)
para(42,753,526,"El resultado depende de que exista un núcleo adecuado. Ninguna de las dos notas resuelve las preguntas generales del problema 644.",11,15)
c.showPage()
c.save()
