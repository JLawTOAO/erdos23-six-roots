-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UBlock5
open U9 U9.Eval U9.Local Finset SimpleGraph
namespace Whole

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch711 : part strongCheck 711 725 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch711

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch725 : part strongCheck 725 740 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch725

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch740 : part strongCheck 740 755 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch740

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch755 : part strongCheck 755 770 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch755

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch770 : part strongCheck 770 784 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch770

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch784 : part strongCheck 784 799 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch784

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch799 : part strongCheck 799 814 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch799

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch814 : part strongCheck 814 829 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch814
end Whole
