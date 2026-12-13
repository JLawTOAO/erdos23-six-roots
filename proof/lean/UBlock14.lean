-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UBlock13
open U9 U9.Eval U9.Local Finset SimpleGraph
namespace Whole

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1659 : part strongCheck 1659 1673 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1659

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1673 : part strongCheck 1673 1688 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1673

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1688 : part strongCheck 1688 1703 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1688

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1703 : part strongCheck 1703 1718 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1703

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1718 : part strongCheck 1718 1733 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1718

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1733 : part strongCheck 1733 1748 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1733

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1748 : part strongCheck 1748 1763 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1748

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma batch1763 : part strongCheck 1763 1778 = true := by
  iterate 3 (all_goals apply halves)
  all_goals decide +kernel
#print axioms Whole.batch1763
end Whole
