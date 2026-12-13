-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UBlock3
open U9 U9.Eval U9.Local Finset SimpleGraph
namespace Whole

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch474 : part strongCheck 474 488 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch474

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch488 : part strongCheck 488 503 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch488

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch503 : part strongCheck 503 518 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch503

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch518 : part strongCheck 518 533 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch518

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch533 : part strongCheck 533 547 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch533

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch547 : part strongCheck 547 562 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch547

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch562 : part strongCheck 562 577 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch562

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch577 : part strongCheck 577 592 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch577
end Whole
