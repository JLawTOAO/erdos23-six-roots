-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UBlock11
open U9 U9.Eval U9.Local Finset SimpleGraph
namespace Whole

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1422 : part strongCheck 1422 1436 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1422

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1436 : part strongCheck 1436 1451 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1436

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1451 : part strongCheck 1451 1466 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1451

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1466 : part strongCheck 1466 1481 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1466

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1481 : part strongCheck 1481 1495 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1481

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1495 : part strongCheck 1495 1510 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1495

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1510 : part strongCheck 1510 1525 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1510

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1525 : part strongCheck 1525 1540 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1525
end Whole
