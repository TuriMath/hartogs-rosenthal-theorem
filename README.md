# Hartogs–Rosenthal theorem

If K is a compact subset of ℂ with planar Lebesgue measure zero, then every continuous f : K → ℂ can be uniformly approximated on K by rational functions. That is, for every ε > 0 there are complex polynomials p and q, with q nonvanishing at every point of K, such that |f(z) − p(z)/q(z)| < ε for all z ∈ K.

**Source:** Wikipedia, "Hartogs–Rosenthal theorem" (section *Statement*); Conway, *A Course in Operator Theory* (2000), pp. 175–176; Gamelin, *Uniform Algebras* (2005), pp. 46–47; Hartogs & Rosenthal, Math. Ann. 104 (1931).
**Status:** verified, Tier 3; proof in TuriMath/hartogs-rosenthal-theorem#3.

## What is checked

`Theorems/HartogsRosenthal/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

The proof is self-contained (no code ported from other libraries) and goes through the Cauchy–Pompeiu formula. Stone–Weierstrass in (z, z̄), with a smooth cutoff, approximates f on K by a compactly supported C¹ function φ. The Cauchy–Pompeiu formula for such φ is proved via polar coordinates (`CP1.lean`), giving φ(l) = −(1/π) ∫ ∂̄φ(z)/(z−l) dA. The integral is cut into a small neighbourhood U of K and the rest. On U, a uniform estimate for the Cauchy kernel (`Kernel.lean`) uses that K has measure zero to make the contribution small. The rest is a Bochner integral of kernels 1/(z−·) with poles off K, which lies in the closure of the rational functions without poles on K (`Approx.lean`, `IntMem.lean`).

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
