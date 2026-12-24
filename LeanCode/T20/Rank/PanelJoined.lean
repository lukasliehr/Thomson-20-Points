import T20.Rank.BulkHigh
import T20.Rank.PanelRows000
import T20.Rank.PanelRows001
import T20.Rank.PanelRows002
import T20.Rank.PanelRows003
import T20.Rank.PanelRows004
import T20.Rank.PanelRows005
import T20.Rank.PanelRows006
import T20.Rank.PanelRows007
import T20.Rank.PanelRows008
import T20.Rank.PanelRows009
import T20.Rank.PanelRows010
import T20.Rank.PanelRows011
import T20.Rank.PanelRows012
import T20.Rank.PanelRows013
import T20.Rank.PanelRows014
import T20.Rank.PanelRows015
import T20.Rank.PanelRows016
import T20.Rank.PanelRows017
import T20.Rank.PanelRows018
import T20.Rank.PanelRows019
import T20.Rank.PanelRows020
import T20.Rank.PanelRows021
import T20.Rank.PanelRows022
import T20.Rank.PanelRows023
import T20.Rank.PanelRows024
import T20.Rank.PanelRows025
import T20.Rank.PanelRows026
import T20.Rank.PanelRows027
import T20.Rank.PanelRows028
import T20.Rank.PanelRows029
import T20.Rank.PanelRows030
import T20.Rank.PanelRows031
import T20.Rank.PanelRows032
import T20.Rank.PanelRows033
import T20.Rank.PanelRows034
import T20.Rank.PanelRows035
import T20.Rank.PanelRows036
import T20.Rank.PanelRows037
import T20.Rank.PanelRows038
import T20.Rank.PanelRows039
import T20.Rank.PanelRows040
import T20.Rank.PanelRows041
import T20.Rank.PanelRows042
import T20.Rank.PanelRows043
import T20.Rank.PanelRows044
import T20.Rank.PanelRows045
import T20.Rank.PanelRows046
import T20.Rank.PanelRows047
import T20.Rank.PanelRows048
import T20.Rank.PanelRows049
import T20.Rank.PanelRows050
import T20.Rank.PanelRows051
import T20.Rank.PanelRows052
import T20.Rank.PanelRows053
import T20.Rank.PanelRows054
import T20.Rank.PanelRows055
import T20.Rank.PanelRows056
import T20.Rank.PanelRows057
import T20.Rank.PanelRows058
import T20.Rank.PanelRows059
import T20.Rank.PanelRows060
import T20.Rank.PanelRows061
import T20.Rank.PanelRows062
import T20.Rank.PanelRows063
import T20.Rank.PanelRows064
import T20.Rank.PanelRows065
import T20.Rank.PanelRows066
import T20.Rank.PanelRows067
import T20.Rank.PanelRows068
import T20.Rank.PanelRows069
import T20.Rank.PanelRows070
import T20.Rank.PanelRows071
import T20.Rank.PanelRows072
import T20.Rank.PanelRows073
import T20.Rank.PanelRows074
import T20.Rank.PanelRows075
import T20.Rank.PanelRows076
import T20.Rank.PanelRows077
import T20.Rank.PanelRows078
import T20.Rank.PanelRows079
import T20.Rank.PanelRows080
import T20.Rank.PanelRows081
import T20.Rank.PanelRows082
import T20.Rank.PanelRows083
import T20.Rank.PanelRows084
import T20.Rank.PanelRows085
import T20.Rank.PanelRows086
import T20.Rank.PanelRows087
import T20.Rank.PanelRows088
import T20.Rank.PanelRows089
import T20.Rank.PanelRows090
import T20.Rank.PanelRows091
import T20.Rank.PanelRows092
import T20.Rank.PanelRows093
import T20.Rank.PanelRows094
import T20.Rank.PanelRows095
import T20.Rank.PanelRows096
import T20.Rank.PanelRows097
import T20.Rank.PanelRows098
import T20.Rank.PanelRows099
import T20.Rank.PanelRows100
import T20.Rank.PanelRows101
import T20.Rank.PanelRows102
import T20.Rank.PanelRows103
import T20.Rank.PanelRows104
import T20.Rank.PanelRows105
import T20.Rank.PanelRows106
import T20.Rank.PanelRows107
import T20.Rank.PanelRows108
import T20.Rank.PanelRows109
import T20.Rank.PanelRows110
import T20.Rank.PanelRows111
import T20.Rank.PanelRows112
import T20.Rank.PanelRows113
import T20.Rank.PanelRows114
import T20.Rank.PanelRows115
import T20.Rank.PanelRows116
import T20.Rank.PanelRows117
import T20.Rank.PanelRows118
import T20.Rank.PanelRows119
import T20.Rank.PanelRows120
import T20.Rank.PanelRows121
import T20.Rank.PanelRows122
import T20.Rank.PanelRows123
import T20.Rank.PanelRows124
import T20.Rank.PanelRows125
import T20.Rank.PanelRows126
import T20.Rank.PanelRows127
import T20.Rank.PanelRows128
namespace T20.Rank.Bulk
open RankAngles Shares Tile
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

theorem allNodes : ∀ i, Linked (physical128.nodes i) (slabs i) (129*16) := by
  intro i
  fin_cases i
  · exact nodes000
  · exact nodes001
  · exact nodes002
  · exact nodes003
  · exact nodes004
  · exact nodes005
  · exact nodes006
  · exact nodes007
  · exact nodes008
  · exact nodes009
  · exact nodes010
  · exact nodes011
  · exact nodes012
  · exact nodes013
  · exact nodes014
  · exact nodes015
  · exact nodes016
  · exact nodes017
  · exact nodes018
  · exact nodes019
  · exact nodes020
  · exact nodes021
  · exact nodes022
  · exact nodes023
  · exact nodes024
  · exact nodes025
  · exact nodes026
  · exact nodes027
  · exact nodes028
  · exact nodes029
  · exact nodes030
  · exact nodes031
  · exact nodes032
  · exact nodes033
  · exact nodes034
  · exact nodes035
  · exact nodes036
  · exact nodes037
  · exact nodes038
  · exact nodes039
  · exact nodes040
  · exact nodes041
  · exact nodes042
  · exact nodes043
  · exact nodes044
  · exact nodes045
  · exact nodes046
  · exact nodes047
  · exact nodes048
  · exact nodes049
  · exact nodes050
  · exact nodes051
  · exact nodes052
  · exact nodes053
  · exact nodes054
  · exact nodes055
  · exact nodes056
  · exact nodes057
  · exact nodes058
  · exact nodes059
  · exact nodes060
  · exact nodes061
  · exact nodes062
  · exact nodes063
  · exact nodes064
  · exact nodes065
  · exact nodes066
  · exact nodes067
  · exact nodes068
  · exact nodes069
  · exact nodes070
  · exact nodes071
  · exact nodes072
  · exact nodes073
  · exact nodes074
  · exact nodes075
  · exact nodes076
  · exact nodes077
  · exact nodes078
  · exact nodes079
  · exact nodes080
  · exact nodes081
  · exact nodes082
  · exact nodes083
  · exact nodes084
  · exact nodes085
  · exact nodes086
  · exact nodes087
  · exact nodes088
  · exact nodes089
  · exact nodes090
  · exact nodes091
  · exact nodes092
  · exact nodes093
  · exact nodes094
  · exact nodes095
  · exact nodes096
  · exact nodes097
  · exact nodes098
  · exact nodes099
  · exact nodes100
  · exact nodes101
  · exact nodes102
  · exact nodes103
  · exact nodes104
  · exact nodes105
  · exact nodes106
  · exact nodes107
  · exact nodes108
  · exact nodes109
  · exact nodes110
  · exact nodes111
  · exact nodes112
  · exact nodes113
  · exact nodes114
  · exact nodes115
  · exact nodes116
  · exact nodes117
  · exact nodes118
  · exact nodes119
  · exact nodes120
  · exact nodes121
  · exact nodes122
  · exact nodes123
  · exact nodes124
  · exact nodes125
  · exact nodes126
  · exact nodes127
  · exact nodes128

theorem allCells : ∀ i, Linked (physical128.cells i) (actualErrors i) (128*19) := by
  intro i
  fin_cases i
  · exact losses000
  · exact losses001
  · exact losses002
  · exact losses003
  · exact losses004
  · exact losses005
  · exact losses006
  · exact losses007
  · exact losses008
  · exact losses009
  · exact losses010
  · exact losses011
  · exact losses012
  · exact losses013
  · exact losses014
  · exact losses015
  · exact losses016
  · exact losses017
  · exact losses018
  · exact losses019
  · exact losses020
  · exact losses021
  · exact losses022
  · exact losses023
  · exact losses024
  · exact losses025
  · exact losses026
  · exact losses027
  · exact losses028
  · exact losses029
  · exact losses030
  · exact losses031
  · exact losses032
  · exact losses033
  · exact losses034
  · exact losses035
  · exact losses036
  · exact losses037
  · exact losses038
  · exact losses039
  · exact losses040
  · exact losses041
  · exact losses042
  · exact losses043
  · exact losses044
  · exact losses045
  · exact losses046
  · exact losses047
  · exact losses048
  · exact losses049
  · exact losses050
  · exact losses051
  · exact losses052
  · exact losses053
  · exact losses054
  · exact losses055
  · exact losses056
  · exact losses057
  · exact losses058
  · exact losses059
  · exact losses060
  · exact losses061
  · exact losses062
  · exact losses063
  · exact losses064
  · exact losses065
  · exact losses066
  · exact losses067
  · exact losses068
  · exact losses069
  · exact losses070
  · exact losses071
  · exact losses072
  · exact losses073
  · exact losses074
  · exact losses075
  · exact losses076
  · exact losses077
  · exact losses078
  · exact losses079
  · exact losses080
  · exact losses081
  · exact losses082
  · exact losses083
  · exact losses084
  · exact losses085
  · exact losses086
  · exact losses087
  · exact losses088
  · exact losses089
  · exact losses090
  · exact losses091
  · exact losses092
  · exact losses093
  · exact losses094
  · exact losses095
  · exact losses096
  · exact losses097
  · exact losses098
  · exact losses099
  · exact losses100
  · exact losses101
  · exact losses102
  · exact losses103
  · exact losses104
  · exact losses105
  · exact losses106
  · exact losses107
  · exact losses108
  · exact losses109
  · exact losses110
  · exact losses111
  · exact losses112
  · exact losses113
  · exact losses114
  · exact losses115
  · exact losses116
  · exact losses117
  · exact losses118
  · exact losses119
  · exact losses120
  · exact losses121
  · exact losses122
  · exact losses123
  · exact losses124
  · exact losses125
  · exact losses126
  · exact losses127
#print axioms allNodes
#print axioms allCells
end T20.Rank.Bulk
