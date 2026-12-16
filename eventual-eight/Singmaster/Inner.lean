/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license. See LICENSE-SingmasterBounds.
Adapted from Singmaster/Main.lean, revision
6bbbb9385706b1188192799e5a863deb31f4d0e1, for the interior theorem only.
The PNT application uses MediumPNT rather than StrongPNT; see MRSTT/PNT.lean.
-/
import Singmaster.MRSTT.Interior
import Singmaster.MRSTT.Distance
import Singmaster.MRSTT.PrimeSums
import Singmaster.MRSTT.ExpSumIntegers
import Singmaster.MRSTT.Vinogradov

set_option autoImplicit false
namespace Singmaster

/-- Matomäki, Radziwiłł, Shao, Tao and Teräväinen, Theorem 1.3. -/
theorem mrstt : MRSTT :=
  mrstt_of_distanceBound (distance_bound (primeEquidistribution_of_expSum
    (norm_sum_eC_inv_pow_le vinogradovEstimate)))

end Singmaster
