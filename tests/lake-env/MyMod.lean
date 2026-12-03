def myUniqueValue : Nat := 42

theorem myUniqueValue_eq : myUniqueValue = 42 := rfl

namespace MyNS
def aUniqueNSValue : Nat := 7
end MyNS

private theorem myUniquePrivate : myUniqueValue = myUniqueValue := rfl
