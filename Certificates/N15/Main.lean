module

public import N15.Endgame
public import N15.Bound

/-!
# Fifteen points: the theorem
-/

@[expose] public section

namespace HE

/-- **The minimal harmonic energy of fifteen points on the three-sphere.** -/
theorem harmonic15 : Harmonic15 := harmonic15_of (B := FP.N15.B) (by decide +kernel) FP.N15.penaltyBound

end HE
