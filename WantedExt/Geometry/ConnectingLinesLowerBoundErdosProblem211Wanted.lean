/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Lines determined by points with few on a line (Erdős Problem 211)

Erdős Problem 211: let `1 ≤ k < n`. Given `n` points in `ℝ²` with at most `n - k` on any line, are
there `≫ k n` lines containing at least two of the points?

This module re-exports the proved statement, and the definitions that moved with it, from
`MathlibExt.Geometry.ConnectingLinesLowerBoundErdosProblem211`, along with its other import
`Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.ConnectingLinesLowerBoundErdosProblem211
