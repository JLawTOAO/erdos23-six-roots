-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UBlock15
open U9 U9.Eval U9.Local Finset SimpleGraph
namespace Whole

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem strict_table : ∀ i < 1897, strongCheck i = true :=
  part.all (part.join (part.join (part.join (part.join (part.join (part.join (part.join batch0 batch14) (part.join batch29 batch44)) (part.join (part.join batch59 batch73) (part.join batch88 batch103))) (part.join (part.join (part.join batch118 batch132) (part.join batch147 batch162)) (part.join (part.join batch177 batch192) (part.join batch207 batch222)))) (part.join (part.join (part.join (part.join batch237 batch251) (part.join batch266 batch281)) (part.join (part.join batch296 batch310) (part.join batch325 batch340))) (part.join (part.join (part.join batch355 batch369) (part.join batch384 batch399)) (part.join (part.join batch414 batch429) (part.join batch444 batch459))))) (part.join (part.join (part.join (part.join (part.join batch474 batch488) (part.join batch503 batch518)) (part.join (part.join batch533 batch547) (part.join batch562 batch577))) (part.join (part.join (part.join batch592 batch606) (part.join batch621 batch636)) (part.join (part.join batch651 batch666) (part.join batch681 batch696)))) (part.join (part.join (part.join (part.join batch711 batch725) (part.join batch740 batch755)) (part.join (part.join batch770 batch784) (part.join batch799 batch814))) (part.join (part.join (part.join batch829 batch843) (part.join batch858 batch873)) (part.join (part.join batch888 batch903) (part.join batch918 batch933)))))) (part.join (part.join (part.join (part.join (part.join (part.join batch948 batch962) (part.join batch977 batch992)) (part.join (part.join batch1007 batch1021) (part.join batch1036 batch1051))) (part.join (part.join (part.join batch1066 batch1080) (part.join batch1095 batch1110)) (part.join (part.join batch1125 batch1140) (part.join batch1155 batch1170)))) (part.join (part.join (part.join (part.join batch1185 batch1199) (part.join batch1214 batch1229)) (part.join (part.join batch1244 batch1258) (part.join batch1273 batch1288))) (part.join (part.join (part.join batch1303 batch1317) (part.join batch1332 batch1347)) (part.join (part.join batch1362 batch1377) (part.join batch1392 batch1407))))) (part.join (part.join (part.join (part.join (part.join batch1422 batch1436) (part.join batch1451 batch1466)) (part.join (part.join batch1481 batch1495) (part.join batch1510 batch1525))) (part.join (part.join (part.join batch1540 batch1554) (part.join batch1569 batch1584)) (part.join (part.join batch1599 batch1614) (part.join batch1629 batch1644)))) (part.join (part.join (part.join (part.join batch1659 batch1673) (part.join batch1688 batch1703)) (part.join (part.join batch1718 batch1733) (part.join batch1748 batch1763))) (part.join (part.join (part.join batch1778 batch1792) (part.join batch1807 batch1822)) (part.join (part.join batch1837 batch1852) (part.join batch1867 batch1882)))))))

end Whole
namespace U9.Eval
theorem all_graphs : ∀ i < 1897, checkGraph i = true :=
  Whole.ordinary_of_strong Whole.strict_table
end U9.Eval

namespace SixRoots
/-- On 25 vertices, every triangle-free graph has a cut of loss at most
25 determined off six freely colored vertices by adjacency to those six. -/
theorem universal_six (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3) : Has G 6 := by
  classical
  by_contra bad
  exact U9.Eval.contradiction9 U9.Eval.all_graphs G tf bad
end SixRoots
#print axioms Whole.strict_table
#print axioms U9.Eval.all_graphs
#print axioms SixRoots.universal_six
