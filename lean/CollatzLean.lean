-- Root module of `CollatzLean` (zero-dependency Lean 4 formalization).
-- See Section 6 of `paper/layer_induced_collatz.tex` for the theorem-to-Lean index.
-- Note: internal comments in `CollatzLean/*.lean` retain sequential development
-- numbering (Conjectures 1-32, Theorems 33-44).
import CollatzLean.Basic
import CollatzLean.Layers
import CollatzLean.Basins
import CollatzLean.Barrier
import CollatzLean.Rigidity
import CollatzLean.EquivClass
import CollatzLean.PrimitiveMaps
import CollatzLean.NoSelfLoops
import CollatzLean.Cycles
import CollatzLean.Combinatorics
import CollatzLean.SievePlateau
import CollatzLean.CycleBounds
import CollatzLean.ParityString
import CollatzLean.H2Cycles
import CollatzLean.GeneralHCycles
import CollatzLean.HercherBootstrap
import CollatzLean.PowerLawDensity
import CollatzLean.PowerLawTwoThirds
