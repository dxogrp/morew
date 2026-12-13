/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Elab.DCP.Registry
public import Morew.DCP.Rules
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public meta import MorewTest.ElabSupport

/-! Shared atoms and candidate checks for DCP discovery and matching. -/

@[expose] public section

namespace MorewTest.DCP.Registry.Source

open Morew Morew.DCP

noncomputable section

/-- A named operation whose fixed parameter is visible to matching. -/
def shiftedExp (a x : ℝ) : ℝ := Real.exp x + a

@[morew_dcp]
def shifted (a : ℝ) : Atom Set.univ .convex (shiftedExp a) where
  sound := convexOn_exp.add (convexOn_const a convex_univ)

def alternate (a : ℝ) : Atom Set.univ .convex (shiftedExp a) := shifted a

def withPremise (a : ℝ) (_h : 0 ≤ a) : Atom Set.univ .convex (shiftedExp a) := shifted a

def pairSum : Atom Set.univ .affine (fun x : Fin 2 → ℝ => x 0 + x 1) where
  sound :=
    (Derivation.ofAffine ((Affine.Certified.id (Fin 2 → ℝ)).eval 0) convex_univ).sound.add
      (Derivation.ofAffine ((Affine.Certified.id (Fin 2 → ℝ)).eval 1) convex_univ).sound

def incompletePair : Atom Set.univ .affine (fun x : Fin 2 → ℝ => x 0 + x 0) where
  sound :=
    (Derivation.ofAffine ((Affine.Certified.id (Fin 2 → ℝ)).eval 0) convex_univ).sound.add
      (Derivation.ofAffine ((Affine.Certified.id (Fin 2 → ℝ)).eval 0) convex_univ).sound

def repeated : Atom Set.univ .affine (fun x : ℝ => x + x) where
  sound := (Curvature.Holds.affineMap (AffineMap.id ℝ ℝ) convex_univ).add
    (Curvature.Holds.affineMap (AffineMap.id ℝ ℝ) convex_univ)

def normAtom {Y : Type} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Atom Set.univ .convex (fun x : Y => ‖x‖) where
  sound := convexOn_univ_norm

def arityExp (x : ℝ) (tag : Nat) : if tag = 0 then ℝ else ℝ → ℝ :=
  if h : tag = 0 then by simpa [h] using Real.exp x
  else by simpa [h] using (fun _ : ℝ => Real.exp x)

def shortArity :
    Atom Set.univ .convex (fun x : ℝ => arityExp x 0) where
  sound := by simpa [Curvature.Holds, arityExp] using convexOn_exp

def longArityOne (a : ℝ) :
    Atom Set.univ .convex (fun x : ℝ => arityExp x 1 a) where
  sound := by simpa [Curvature.Holds, arityExp] using convexOn_exp

def longArityTwo (a : ℝ) :
    Atom Set.univ .convex (fun x : ℝ => arityExp x 2 a) where
  sound := by simpa [Curvature.Holds, arityExp] using convexOn_exp

namespace Scoped

@[scoped morew_dcp]
def shifted (a : ℝ) : Atom Set.univ .convex (shiftedExp a) := Source.shifted a

end Scoped

@[morew_dcp]
private def hidden (a : ℝ) : Atom Set.univ .convex (shiftedExp a) := shifted a

end

open Lean Lean.Elab.Term Morew.Elab.DCP

/-- Check the ordered candidates for a typed application. -/
meta def checkCandidates (source : TSyntax `term) (expected : Array Name) :
    TermElabM (Array Registry.Entry) := do
  let candidates ← Registry.candidateEntries (← elaborateUnchecked source)
  unless candidates.map (·.declaration) == expected do
    throwError "unexpected shape-indexed atom candidates {candidates.map (·.declaration)}"
  return candidates

end MorewTest.DCP.Registry.Source
