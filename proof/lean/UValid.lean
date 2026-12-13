-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @wcwishson, Left to Solve #269742. See NOTICE.
import UData
namespace U9.Eval
open Local Finset
set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000000 in
lemma packetAll : ∀ i < 14, (packetTest) i = true :=
  part.all (part.join (b:=7) (part.join (b:=3) (part.join (b:=1) (by decide +kernel)
    (part.join (b:=2) (by decide +kernel)
    (by decide +kernel)))
    (part.join (b:=5) (part.join (b:=4) (by decide +kernel)
    (by decide +kernel))
    (part.join (b:=6) (by decide +kernel)
    (by decide +kernel))))
    (part.join (b:=10) (part.join (b:=8) (by decide +kernel)
    (part.join (b:=9) (by decide +kernel)
    (by decide +kernel)))
    (part.join (b:=12) (part.join (b:=11) (by decide +kernel)
    (by decide +kernel))
    (part.join (b:=13) (by decide +kernel)
    (by decide +kernel)))))
end U9.Eval

#print axioms U9.Eval.packetAll
