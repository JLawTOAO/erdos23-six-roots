-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UBlock10
open U9 U9.Eval U9.Local Finset SimpleGraph
namespace Whole

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1303 : part strongCheck 1303 1317 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1303

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1317 : part strongCheck 1317 1332 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1317

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1332 : part strongCheck 1332 1347 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1332

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1347 : part strongCheck 1347 1362 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1347

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1362 : part strongCheck 1362 1377 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1362

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1377 : part strongCheck 1377 1392 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1377

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1392 : part strongCheck 1392 1407 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1392

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1407 : part strongCheck 1407 1422 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1407
end Whole
