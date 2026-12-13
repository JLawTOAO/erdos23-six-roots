-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UBlock1
open U9 U9.Eval U9.Local Finset SimpleGraph
namespace Whole

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch237 : part strongCheck 237 251 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch237

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch251 : part strongCheck 251 266 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch251

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch266 : part strongCheck 266 281 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch266

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch281 : part strongCheck 281 296 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch281

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch296 : part strongCheck 296 310 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch296

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch310 : part strongCheck 310 325 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch310

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch325 : part strongCheck 325 340 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch325

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch340 : part strongCheck 340 355 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch340
end Whole
