-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UBlock2
open U9 U9.Eval U9.Local Finset SimpleGraph
namespace Whole

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch355 : part strongCheck 355 369 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch355

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch369 : part strongCheck 369 384 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch369

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch384 : part strongCheck 384 399 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch384

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch399 : part strongCheck 399 414 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch399

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch414 : part strongCheck 414 429 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch414

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch429 : part strongCheck 429 444 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch429

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch444 : part strongCheck 444 459 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch444

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch459 : part strongCheck 459 474 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch459
end Whole
