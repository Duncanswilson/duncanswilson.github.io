import Geometry.Flags
import Geometry.CoordinateFlags
import Geometry.Walks
import Geometry.GF64

/-!
# Formalized construction: scope

This module defines the actual finite-coordinate polarity-folded flag graph
of `unbounded.pdf`, proves its vertex type finite and nonempty over a finite
field, proves the polarity involution and its compatibility symmetry, and
proves the walk lifting/projection statements including exact parity.

The witness counts, separation, endpoint counts, routing bound, exact diameter,
and strict equilibrium are proved in further Geometry modules and assembled
in `Main.lean`. Import `UnboundedSSE` for the complete theorem.
-/
