-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UMargin
open U9 U9.Eval U9.Local Finset SimpleGraph
namespace Whole

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch0 : part strongCheck 0 14 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch14 : part strongCheck 14 29 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch14

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch29 : part strongCheck 29 44 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch29

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch44 : part strongCheck 44 59 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch44

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch59 : part strongCheck 59 73 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch59

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch73 : part strongCheck 73 88 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch73

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch88 : part strongCheck 88 103 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch88

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch103 : part strongCheck 103 118 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch103
end Whole
