import LeanVerify.Transitions
namespace LeanVerify
def guardSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= guardMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
