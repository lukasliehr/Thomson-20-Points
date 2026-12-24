import T20.CensusCachedOps
import T20.CensusCompactFuse
namespace T20.PackedCensus.Sparse
open CAP CAP.Enum
noncomputable section
def legal (d : Nat) := CAP.slot 400 37679592902530033370338425003352131609760036414479328541387579162190012571205928289740990440632019701382552940936322763474703682472654060306672027625895914153946228677555376765479590148046791859447633450274855729423075273422344292170263545800960584332851605730343569586058992254850215349030432912640942610724665663750457773007676450728037191949481136215273218951535339332389918200673903596838700962806338308208635327432832562442890969376135429669882713504925725920598724328615251748812025948468188467933556860312162200099520290439068304613676587778644627986769450768661827246137212688065282937856191835580820551393850550769990448488398070443550134519365037615124184151303137428037808751541526664618304977658078994603442863695802866009428670232403807841845626435408663598629898028603542791362925291273771298721712085284775185026701461337367623760045691308682484551793002905268278435033480255393964333622848811187865090775606003263813829975599888869768751489440013932474099178733690568027137235900695221725428233967232817532142364968887044673279105887485180833349629592076140875299745254959998704048067971884259068678097212808656215861939900560922370591265514657074811859498671372826474309566828166836757756685806383874942877215305966320665040343102331009637279640957335161412370270395903919748591532046052543219465149311209383918139674739184983217753212060469892453288072880129993133999861682272540339382056784112759393441788951681065688938930157434638311515710427903641058593867885702035263548659130857629477207045155273602417211752863279187377843981530742730214333954812612403187720062790715530610053161580198660899985483035256228325644201116634241770110834310008803122454798550152736911609640610164596483628014837473879944257086904940335799878339063269017654348339983987808739373656649354203245383719922429744406967540282755534411491547042847762455360067699307904158183127926824692978430621499820517587538843234013016912512119123664313757616008102627958517722916920560886012432965829301392242373682478759615350299185707909810024880309174953851568412701950582225518992210185283712632981893663300747064602277912269706806151059967923240882188273338937257780882210090832023430144650366532223991592070558468446720425413373529523650519072333773785545944709104831493841046996340923777265567996958250473864894297597219843715002703328907916102918447143183072330609500987568082175123388090695024640 d
def endpointS (w : Nat) := Thin.field w 155 31
def endpointR (w : Nat) := Thin.field w 109 31
def accepted (count i : Nat) (D : Thin.RingData) (w s r : Nat) :=
  let arc := arcWord D.prefixes s r i
  Nat.blt r 20 && Nat.blt (Thin.idx w) count &&
    Nat.beq (w &&& (CAP.mask 65)) (Fused.tagVal (Thin.idx w) i arc.1 arc.2)
def scan (count jobs first i : Nat) (D : Thin.RingData) : Nat → Nat
 | 0 => 0
 | k+1 => frcN (Thin.job jobs (first+k)) fun w => frcN (endpointS w) fun s => frcN (endpointR w) fun r =>
    if accepted count i D w s r then scan count jobs first i D k ||| (1 <<< (20*s+r))
    else scan count jobs first i D k

def ring (pat : Nat → Nat) (count n g i old jobs total : Nat) (D : Thin.RingData) :=
  Cached.partialBasic g n i old D && frcN (CAP.slot 16 D.replies 0) fun first =>
  frcN (CAP.slot 16 D.replies 1) fun len => Nat.ble (first+len) total &&
  frcN (scan count jobs first i D len) fun seen => frcN (legal D.degree) fun legalSet =>
  Nat.beq (seen &&& legalSet) legalSet ||
    frcN (Thin.basis old D D.degree) fun b => frcN (pat (CAP.slot 5 old i)) fun p =>
      allBelow (Thin.test old b seen p D) D.degree

def rawRing (w off : Nat) :=
  let d := Thin.readBytes w off 1
  let plen := (20*(d+1)+7)/8
  let flen := (5*d+7)/8
  Thin.RingData.mk d (Thin.readBytes w (off+1) flen) 0 (Thin.readBytes w (off+1+flen) plen)
    (Thin.readBytes w (off+1+flen+plen) 4)
def core (pat : Nat → Nat) (jobs total count n g w old mask witness unused q : Nat) (good : Bool) :=
  (Thin.quickLayout g q && Nat.beq unused 0) && allBelow (fun i =>
    (Thin.highSkip n i unused witness old || Thin.tableSkip n i old mask unused good) ||
    frcN (Thin.readBytes w (24+2*i) 2) fun off => Thin.withRing (rawRing w off) (ring pat count n g i old jobs total)) n

def coreInput (pat : Nat → Nat) (jobs total count n g w h old : Nat) :=
  frcN (Thin.centers n h) fun mask => Thin.forceB (Thin.allDegrees n old) fun good =>
  Thin.force3 (Thin.readBytes w (24+2*n) 1) (Thin.col24 g n) (Thin.readBytes w 0 24) fun witness unused q =>
    core pat jobs total count n g w old mask witness unused q good
def input (jobs total count n g w h old : Nat) :=
  frcN (ProfileCache.bank n h) fun v => coreInput (ProfileCache.extract v) jobs total count n g w h old
def row (jobs total count n g w : Nat) :=
  Thin.fromDegrees (Thin.degrees g 20) (fun ds => Thin.histLanes ds 20) (input jobs total count n g w)
def bundled (dst : Nat → Nat) (count n g w : Nat) :=
  frcN (Thin.totalAt n w) fun total => frcN (Thin.jobsAt n w total) fun jobs =>
  Fused.matchBatch dst g n jobs total && row jobs total count n g w
def replay (src dst : Nat → Nat) (count n base size bounds bytes : Nat) :=
  Thin.windowMap src base size bounds bytes (bundled dst count n)
inductive Covered (src dst : Nat → Nat) (n count : Nat) : Nat → Nat → Prop
 | checked {a size limits w : Nat} : replay src dst count n a size limits w=true → Covered src dst n count a (a+size)
 | join {a b c : Nat} : Covered src dst n count a b → Covered src dst n count b c → Covered src dst n count a c
end
end T20.PackedCensus.Sparse
