-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UBlock14
open U9 U9.Eval U9.Local Finset SimpleGraph
namespace Whole

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1778 : part strongCheck 1778 1792 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1778

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1792 : part strongCheck 1792 1807 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1792

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1807 : part strongCheck 1807 1822 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1807

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1822 : part strongCheck 1822 1837 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1822

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1837 : part strongCheck 1837 1852 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1837

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1852 : part strongCheck 1852 1867 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1852

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1867 : part strongCheck 1867 1882 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1867

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1882 : part strongCheck 1882 1897 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1882
end Whole
