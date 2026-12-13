-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UBlock7
open U9 U9.Eval U9.Local Finset SimpleGraph
namespace Whole

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch948 : part strongCheck 948 962 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch948

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch962 : part strongCheck 962 977 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch962

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch977 : part strongCheck 977 992 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch977

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch992 : part strongCheck 992 1007 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch992

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1007 : part strongCheck 1007 1021 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1007

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1021 : part strongCheck 1021 1036 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1021

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1036 : part strongCheck 1036 1051 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1036

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1051 : part strongCheck 1051 1066 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1051
end Whole
