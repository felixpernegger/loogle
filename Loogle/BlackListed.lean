/-
Copyright (c) 2019 Robert Y. Lewis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Simon Hudon, Scott Morrison, Keeley Hoek, Robert Y. Lewis,
Floris van Doorn, E.W.Ayers, Arthur Paulino
-/
module

public import Lean

@[expose] public section

namespace Loogle

open Lean Meta

/-- Decides whether a declaration should be hidden from the user.

This follows the same logic as doc-gen4's `isBlackListed`
(see `DocGen4/Process/DocInfo.lean`):
- Projection functions (structure field accessors) are always shown.
- Declarations without source ranges are hidden (these are auto-generated, e.g.
  `injEq`, `sizeOf_spec`, `ctorIdx`).
- Declarations with internal names, auxiliary recursors, no-confusion lemmas,
  matchers, and recursors are hidden.

Unlike doc-gen4, private declarations are judged by their user-facing name, so those
written by people are not blacklisted (auto-generated ones, such as `foo._proof_1` of a
private `foo`, still are). Loogle indexes them and hides them at query time unless asked for.
-/
def isBlackListed {m} [Monad m] [MonadEnv m] [MonadLiftT BaseIO m]
    (declName : Name) : m Bool := do
  if (← getEnv).isProjectionFn declName then return false
  match ← findDeclarationRanges? declName with
  | some _ =>
    let env ← getEnv
    -- `_private.Mod.0.foo` is itself an internal name.
    let userName := privateToUserName declName
    pure (userName.isInternal)
    <||> (pure <| isAuxRecursor env declName)
    <||> (pure <| isNoConfusion env declName)
    <||> (pure <| userName.isInternalDetail)
    <||> isRec declName
    <||> isMatcher declName
  | none => return true

end Loogle
