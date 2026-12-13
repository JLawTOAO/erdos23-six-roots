-- Jeremy Lawrence, December 2026. Developed with OpenAI Codex.
-- Modified and extended from @lastguru-net, Left to Solve #271492. See NOTICE.
import C90Batch5
open scoped Classical BigOperators
open Finset SixDense
set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Six89
namespace Low90
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma small : Solves limit := by

  have hj7 : Jumps 6 cr6 cr7 cj7 := fun i _ hs => jump_ok cchecked7 i hs

  have hj8 : Jumps 7 cr7 cr8 cj8 := fun i _ hs => jump_ok cchecked8 i hs

  have cert0 := simple_cert hj7 hj8 hbound (add_verified h0 (add_verified h1 (add_verified h2 (add_verified h3 (add_verified h4 (add_verified h5 h6))))))

  have cert1 := pair_cert (gate := limit) hj7 hj8 hbound 0 hk0 hg0 hd0 he0 ho0 hf0 (combine_flags b0_0 (combine_flags b0_1 (combine_flags b0_2 (combine_flags b0_3 (combine_flags b0_4 (combine_flags b0_5 (combine_flags b0_6 (combine_flags b0_7 (combine_flags b0_8 (combine_flags b0_9 (combine_flags b0_10 (combine_flags b0_11 (combine_flags b0_12 b0_13)))))))))))))

  have cert2 := pair_cert (gate := limit) hj7 hj8 hbound 32 hk1 hg1 hd1 he1 ho1 hf1 (combine_flags b1_0 (combine_flags b1_1 (combine_flags b1_2 (combine_flags b1_3 (combine_flags b1_4 (combine_flags b1_5 (combine_flags b1_6 b1_7)))))))

  have cert3 := pair_cert (gate := limit) hj7 hj8 hbound 48 hk2 hg2 hd2 he2 ho2 hf2 (combine_flags b2_0 (combine_flags b2_1 (combine_flags b2_2 (combine_flags b2_3 (combine_flags b2_4 (combine_flags b2_5 (combine_flags b2_6 b2_7)))))))

  have cert4 := pair_cert (gate := limit) hj7 hj8 hbound 56 hk3 hg3 hd3 he3 ho3 hf3 (combine_flags b3_0 (combine_flags b3_1 (combine_flags b3_2 (combine_flags b3_3 (combine_flags b3_4 b3_5)))))

  have cert5 := pair_cert (gate := limit) hj7 hj8 hbound 12 hk4 hg4 hd4 he4 ho4 hf4 (combine_flags b4_0 (combine_flags b4_1 (combine_flags b4_2 b4_3)))

  have cert6 := pair_cert (gate := limit) hj7 hj8 hbound 44 hk5 hg5 hd5 he5 ho5 hf5 (combine_flags b5_0 (combine_flags b5_1 (combine_flags b5_2 b5_3)))

  have cert7 := pair_cert (gate := limit) hj7 hj8 hbound 30 hk6 hg6 hd6 he6 ho6 hf6 (combine_flags b6_0 b6_1)

  exact conclude ccover8 (((((((cert0.add cert1).add cert2).add cert3).add cert4).add cert5).add cert6).add cert7) ok

end Low90

theorem sparse_six90 (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (low : edges G ≤ 180) : ∃ c, UsesSix G c ∧ loss G c ≤ 50 := by
  by_contra no
  apply Low90.small G tf low
  intro c hc
  obtain ⟨k,hk⟩ := loss_double G c
  by_contra! hlt
  exact no ⟨c, hc, by omega⟩

end Six89

#check Six89.sparse_six90
#print axioms Six89.sparse_six90
