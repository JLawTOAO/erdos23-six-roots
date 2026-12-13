-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UBlock9
open U9 U9.Eval U9.Local Finset SimpleGraph
namespace Whole

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1185 : part strongCheck 1185 1199 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1185

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1199 : part strongCheck 1199 1214 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1199

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1214 : part strongCheck 1214 1229 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1214

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1229 : part strongCheck 1229 1244 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1229

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1244 : part strongCheck 1244 1258 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1244

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1258 : part strongCheck 1258 1273 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1258

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1273 : part strongCheck 1273 1288 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1273

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1288 : part strongCheck 1288 1303 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1288
end Whole
