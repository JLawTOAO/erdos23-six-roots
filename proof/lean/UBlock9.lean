-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UBlock8
open U9 U9.Eval U9.Local Finset SimpleGraph
namespace Whole

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1066 : part strongCheck 1066 1080 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1066

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1080 : part strongCheck 1080 1095 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1080

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1095 : part strongCheck 1095 1110 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1095

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1110 : part strongCheck 1110 1125 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1110

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1125 : part strongCheck 1125 1140 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1125

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1140 : part strongCheck 1140 1155 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1140

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1155 : part strongCheck 1155 1170 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1155

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1170 : part strongCheck 1170 1185 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1170
end Whole
