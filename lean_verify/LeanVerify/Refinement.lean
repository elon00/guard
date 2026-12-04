import LeanVerify.Correctness
namespace LeanVerify
def guardInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (guardMint guardInit 2 (2 * guardUnitCostWei)).isSome = true := by decide
example : guardMint { guardInit with locked := 2 } 1 guardUnitCostWei = none := by decide
example : guardAcceptOwner guardInit 0 = none := by decide
end LeanVerify
