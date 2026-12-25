import Replay

open ReplyParadox.Generic
#print axioms same_diversity
#print axioms kept_floor
#print axioms author_monotone
#print axioms dominates_published
#print axioms runRepaired_spec
open ReplyParadox.Swap
#print axioms donor_involution
#print axioms untouched
#print axioms network_unchanged
#print axioms source_involution
#print axioms diversity_source
#print axioms first_goes_to_max
#print axioms runSwap_spec

-- Concrete IEEE-754 replays below also rely on the native compiler.
open value_model.ReplyParadox
#print axioms tournament
#print axioms author_loses_first_place
#print axioms tight_loss
#print axioms one_step_hundred_places
#print axioms Replay.repaired_crowd
#print axioms Replay.swap_crowd
#print axioms Replay.same_leader
#print axioms Replay.swap_same_leader
#print axioms Replay.top_two_can_lose_an_author
