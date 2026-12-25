-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Defs

/-!
# The trial profile

`rho` is the bound `1 / R` on the curvatures, `rho = 0` for walls that do not bend away from the fluid.
The profile falls from the wall like `1 - tanh (k s)`; for walls that bend away the height `s` is replaced by
`xi rho s = s / (1 + rho s)`.
-/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Real

/-- The reduced height `s / (1 + s / R)`, with `rho = 1 / R`. -/
noncomputable def xi (rho s : ℝ) : ℝ := s / (1 + rho * s)

/-- The function `g` of the paper: `k sech² (k xi) / (1 + rho s) ^ 4`. For `rho = 0` it is `k sech² (k s)`. -/
noncomputable def prof (k rho s : ℝ) : ℝ := k / cosh (k * xi rho s) ^ 2 / (1 + rho * s) ^ 4

/-- The integral of `prof` from the wall up to the height `s`. -/
noncomputable def Gam (k rho s : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, prof k rho r

end HeatLimit
