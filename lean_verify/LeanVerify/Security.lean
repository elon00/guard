import LeanVerify.Invariants
namespace LeanVerify
theorem guard_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : guardMint st amt val = none := by
  simp [guardMint, hLock]

theorem guard_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * guardUnitCostWei) : guardMint st amt val = none := by
  unfold guardMint
  simp [Nat.not_le_of_lt hUnder]

theorem guard_zero_owner_rejected (st : ContractState) :
    guardAcceptOwner st 0 = none := by
  simp [guardAcceptOwner]
end LeanVerify
