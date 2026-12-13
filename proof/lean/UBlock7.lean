-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UBlock6
open U9 U9.Eval U9.Local Finset SimpleGraph
namespace Whole

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch829 : part strongCheck 829 843 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch829

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch843 : part strongCheck 843 858 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch843

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch858 : part strongCheck 858 873 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch858

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch873 : part strongCheck 873 888 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch873

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch888 : part strongCheck 888 903 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch888

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch903 : part strongCheck 903 918 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch903

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch918 : part strongCheck 918 933 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch918

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch933 : part strongCheck 933 948 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch933
end Whole
