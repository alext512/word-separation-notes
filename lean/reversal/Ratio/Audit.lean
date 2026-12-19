import Returns.Check
import Ratio.Check
import Ratio.EstimateCheck
import Ratio.ConstructionCheck
import Ratio.DirectCheck
import Ratio.Result
import Models.Example

#print DFA.Verification.Tables
#print DFA.Verification.Family.orders
#print DFA.Verification.Family.model
#print WordSeparation.Ratio.IdentityEstimate
#print WordSeparation.Ratio.Strong
#print WordSeparation.Ratio.BalancedStrong
#print WordSeparation.Models.DLimit
#print WordSeparation.Models.NLimit
#print WordSeparation.Models.ratios
#check @DFA.Verification.Tables.blocks
#print axioms DFA.Verification.Tables.blocks
#check @DFA.Verification.Tables.numbers
#print axioms DFA.Verification.Tables.numbers
#check @DFA.Revision.Paper.permutation_bound
#print axioms DFA.Revision.Paper.permutation_bound
#check @DFA.Revision.Paper.identity_lengths
#print axioms DFA.Revision.Paper.identity_lengths
#check @WordSeparation.Ratio.upstream_short
#print axioms WordSeparation.Ratio.upstream_short
#check @WordSeparation.Ratio.upstream_real
#print axioms WordSeparation.Ratio.upstream_real
#check @WordSeparation.Ratio.strong
#print axioms WordSeparation.Ratio.strong
#check @WordSeparation.Ratio.strong_via_estimate
#print axioms WordSeparation.Ratio.strong_via_estimate
#check @WordSeparation.Ratio.strong_floor
#print axioms WordSeparation.Ratio.strong_floor
#check @WordSeparation.Ratio.balanced
#print axioms WordSeparation.Ratio.balanced
#check @WordSeparation.Ratio.strong_library
#print axioms WordSeparation.Ratio.strong_library
#check @WordSeparation.Ratio.strong_either
#print axioms WordSeparation.Ratio.strong_either
#check @WordSeparation.Ratio.synchronized
#print axioms WordSeparation.Ratio.synchronized
#check @WordSeparation.Models.Example.costs
#print axioms WordSeparation.Models.Example.costs
#check @WordSeparation.Models.Example.languages
#print axioms WordSeparation.Models.Example.languages
#check @WordSeparation.Models.Example.single
#print axioms WordSeparation.Models.Example.single
