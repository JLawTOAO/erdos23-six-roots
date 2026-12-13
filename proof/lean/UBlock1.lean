-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UBlock0
open U9 U9.Eval U9.Local Finset SimpleGraph
namespace Whole

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch118 : part strongCheck 118 132 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch118

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch132 : part strongCheck 132 147 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch132

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch147 : part strongCheck 147 162 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch147

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch162 : part strongCheck 162 177 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch162

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch177 : part strongCheck 177 192 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch177

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch192 : part strongCheck 192 207 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch192

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch207 : part strongCheck 207 222 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch207

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch222 : part strongCheck 222 237 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch222
end Whole
