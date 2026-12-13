-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UBlock4
open U9 U9.Eval U9.Local Finset SimpleGraph
namespace Whole

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch592 : part strongCheck 592 606 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch592

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch606 : part strongCheck 606 621 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch606

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch621 : part strongCheck 621 636 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch621

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch636 : part strongCheck 636 651 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch636

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch651 : part strongCheck 651 666 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch651

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch666 : part strongCheck 666 681 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch666

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch681 : part strongCheck 681 696 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch681

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch696 : part strongCheck 696 711 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch696
end Whole
