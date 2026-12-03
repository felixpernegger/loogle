/-
Copyright (c) 2023 Joachim Breitner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
module

public import Lean
public import Loogle.Pickle

public import Loogle.Cache
public import Loogle.NameRel
public import Loogle.TreeMap
public import Loogle.BlackListed
public import Loogle.Trie
public import Loogle.Parsers

/-!
# The `#find` command and tactic.
-/

@[expose] public section

open Lean Meta Elab

/-!
## Formatting utilities
-/

/-- Puts `MessageData` into a bulleted list -/
def MessageData.bulletList (xs : Array MessageData) : MessageData :=
  MessageData.joinSep (xs.toList.map (m!"• " ++ ·)) Format.line

/-- Formats a list of names and types, as you would expect from a lemma-searching command.  -/
def MessageData.bulletListOfConstsAndTypes {m} [Monad m] [MonadEnv m] [MonadError m]
    (names : Array (Name × Expr)) (showTypes : Bool := false) : m MessageData := do
    let ms ← names.mapM fun (n,t) => do
      let n := .ofConst (← mkConstWithLevelParams n)
      if showTypes then
        return m!"{n} : {t}"
      else
        return n
    pure (MessageData.bulletList ms)
/-!
## Name sorting
-/

namespace Loogle.Find

/-- Sorts a thing with a name so that names defied in modules that come earlier (as per `ModuleIdx`)
come earlier. Within one module, sort according to given function, and finally by Name.
-/
def sortByModule' {m} [Monad m] [MonadEnv m] {α} (name : α → Name) (f : α → Nat)
    (ns : Array α) : m (Array (α × Option ModuleIdx)) := do
  let env ← getEnv
  return ns
    |>.map (fun x => (env.getModuleIdxFor? (name x), f x, x))
    -- Sort by modindex and then by the given predicate
    -- A ModIdx of none means locally defined, we put them first.
    -- The modindex corresponds to a topological sort of the modules, so basic lemmas come earlier.
    |>.qsort (fun (mi₁, k₁, x₁) (mi₂, k₂, x₂) =>
      match mi₁, mi₂ with
      | none, none => Nat.blt k₁ k₂ || Nat.beq k₁ k₂ && Name.lt (name x₁) (name x₂)
      | none, some _ => true
      | some _, none => false
      | some mi₁, some mi₂ =>
        Nat.blt mi₁ mi₂ ||
        Nat.beq mi₁ mi₂ && (Nat.blt k₁ k₂ || Nat.beq k₁ k₂ && Name.lt (name x₁) (name x₂)))
    |>.map fun (mi, _k, x) => (x, mi)

/-- See `sortByModule'` --/
def sortByModule {m} [Monad m] [MonadEnv m] {α} (name : α → Name) (f : α → Nat)
    (ns : Array α) : m (Array α) := do
  return (← sortByModule' name f ns).map (·.1)

/-- In lieu of an real `Lean.Expr.size` function, explicitly fold for now -/
def exprSize (e : Expr ) : Nat := go e 0
  where go : Expr → Nat → Nat
    | Expr.forallE _ d b _, c  => go b (go d (c + 1))
    | Expr.lam _ d b _, c      => go b (go d (c + 1))
    | Expr.letE _ t v b _, c   => go b (go v (go t (c + 1)))
    | Expr.app f a, c          => go a (go f (c + 1))
    | Expr.mdata _ b, c        => go b (c + 1)
    | Expr.proj _ _ b, c       => go b (c + 1)
    | _, c                     => c + 1

/-!
## Matching term patterns against conclusions or any subexpression
-/

/-- Comparing `HeadIndex` for whether the terms could be equal; for `HeadIndex.mvar` we have no
information. -/
def canMatch : HeadIndex → HeadIndex → Bool
  | .mvar _, _ => true
  | _, .mvar _ => true
  | hi₁, hi₂ => hi₁ == hi₂

/-- A predicate on `ConstantInfo` -/
def ConstMatcher := ConstantInfo → MetaM Bool

partial def matchHyps : List Expr → List Expr → List Expr → MetaM Bool
  | p::ps, oldHyps, h::newHyps => do
    let pt ← inferType p
    let t ← inferType h
    if (← isDefEq pt t) then
      matchHyps ps [] (oldHyps ++ newHyps)
    else
      matchHyps (p::ps) (h::oldHyps) newHyps
  | [], _, _    => pure true
  | _::_, _, [] => pure false

/-- Like defEq, but the pattern is a function type, matches parameters up to reordering -/
def matchUpToHyps (pat: AbstractMVarsResult) (head : HeadIndex) (e : Expr) : MetaM Bool := do
  forallTelescope e fun e_params e_concl ↦ do
    if canMatch head e_concl.toHeadIndex then
      let (_, _, pat_e) ← openAbstractMVarsResult pat
      let (pat_params, _, pat_concl) ← forallMetaTelescope pat_e
      isDefEq e_concl pat_concl <&&> matchHyps pat_params.toList [] e_params.toList
    else
      pure false

/-- Takes a pattern (of type `Expr`), and returns a matcher that succeeds if the conclusion of the
lemma matches the pattern.  If the pattern is a function type, it matches up to parameter
reordering. -/
def matchConclusion (t : Expr) : MetaM ConstMatcher := withReducible do
  let head := (← forallMetaTelescope t).2.2.toHeadIndex
  let pat ← abstractMVars (← instantiateMVars t)
  pure fun (c : ConstantInfo) => withReducible do
    let cTy := c.instantiateTypeLevelParams (← mkFreshLevelMVars c.numLevelParams)
    matchUpToHyps pat head cTy

/--
A wrapper around `Lean.Meta.forEachExpr'` that checks if any subexpression matches the
predicate. The `pre` predicate is used to prune subexpressions eagerly.
-/
def Lean.Meta.anyExpr (input : Expr) (pre : Expr → MetaM Bool) (pred : Expr → MetaM Bool) : MetaM Bool := do
  let found  ← IO.mkRef false
  Lean.Meta.forEachExpr' input fun sub_e => do
    unless ← pre sub_e do return false
    if ← pred sub_e then found.set true
    -- keep searching if we haven't found it yet
    not <$> found.get
  found.get

/--
Used to prune the search early: Checks that all consts mentioned in `consts` appear
in `e`.
-/
def checkUsedConsts (consts : NameSet) (e : Expr) : MetaM Bool := do
  -- This used to be
  -- consts.subset e.getUsedConstantsAsSet
  -- and should be changed back when and if `NameSet` supports `subset` again
  let s := e.getUsedConstantsAsSet
  for n in consts do
    unless s.contains n do
      return false
  return true

/-- Takes a pattern (of type `Expr`), and returns a matcher that succeeds if _any_ subexpression
matches that patttern. If the pattern is a function type, it matches up to parameter reordering. -/
def matchAnywhere (t : Expr) : MetaM ConstMatcher := withReducible do
  let patConsts := t.getUsedConstantsAsSet
  let head := (← forallMetaTelescope t).2.2.toHeadIndex
  let pat ← abstractMVars (← instantiateMVars t)
  pure fun (c : ConstantInfo) => withReducible do
    let cTy := c.instantiateTypeLevelParams (← mkFreshLevelMVars c.numLevelParams)
    -- NB: Lean.Meta.forEachExpr`' handles nested foralls in one go, so
    -- in `(a → b → c)`, it will never vist `b → c`.
    -- But since we use `matchUpToHyps` instead of `isDefEq` directly, this is ok.
    Lean.Meta.anyExpr cTy (checkUsedConsts patConsts) (matchUpToHyps pat head)

/-!
## The two indexes used

`#find` uses two indexes: One mapping names to names of constants that mention
that name anywhere, which is the primary index that we use.

Additionaly, for queries that involve _only_ lemma name fragments, we maintain a suffix trie
of lemma names.

Private declarations written by people are indexed as well (see `Loogle.isBlackListed`); `find`
drops them unless they are asked for. The suffix trie stores them under their user-facing name.
-/

/-- For all names `n` mentioned in the type of the constant `c`, add a mapping from
`n` to `c.name` to the relation. -/
def addDecl (name : Lean.Name) (c : ConstantInfo) (m : NameRel) : MetaM NameRel := do
  if ← Loogle.isBlackListed name then
    return m
  let consts := c.type.getUsedConstantsAsSet
  return consts.foldl (init := m) fun m n => m.insert n name


/-- A suffix trie for `Name`s -/
def SuffixTrie := Loogle.Trie (Array Name)
deriving Nonempty

/-- Insert a `Name` into a `SuffixTrie`, keyed by its user-facing name (so that a private
declaration is found by the name it was declared with). -/
def SuffixTrie.insert (t : SuffixTrie) (n : Lean.Name) : SuffixTrie := Id.run $ do
  let mut t := t
  let s := (privateToUserName n).toString.toLower
  for i in List.range s.length do -- do not consider the empty suffix
    let suf := (s.drop i).copy
    t := t.upsert suf fun ns? => ns? |>.getD #[] |>.push n
  pure t

/-- Insert a declaration into a `SuffixTrie`, if the name isn't blacklisted. -/
def SuffixTrie.addDecl (name : Lean.Name) (_ : ConstantInfo) (t : SuffixTrie) :
    MetaM SuffixTrie := do
  if ← Loogle.isBlackListed name then
    return t
  return t.insert name

-- /-- Search the suffix trie, returning an empty array if nothing matches -/
def SuffixTrie.find (t : SuffixTrie) (s : String) : NameSet :=
  t.findPrefix s.toLower |>.map .ofArray |>.foldl (init := {}) NameSet.append

/-- Search the suffix trie, returning an empty array if nothing matches -/
def SuffixTrie.findSuffix (t : SuffixTrie) (s : String) : Array Name :=
  (Loogle.Trie.find? t s.toLower).getD #[]

open Loogle.Cache

/-- The index used by `#find`: A declaration cache with a `NameRel` mapping names to the name
of constants they are mentinend in, and a declaration cache storing a suffix trie. -/
structure Index where mk'' ::
  /-- Maps names to the names of constants they are mentioned in. -/
  nameRelCache : DeclCache2 NameRel
  /-- Suffix trie of lemma names -/
  trieCache: DeclCache2 SuffixTrie
deriving Nonempty

-- NB: In large files it may be slightly wasteful to calculate a full NameSet for the local
-- definition upon every invocation of `#find`, and a linear scan might work better. For now,
-- this keeps the code below more uniform.

/-- Create a fresh index.  -/
def Index.mk : IO Index := do
  let c1 ← DeclCache2.mk "#find: init cache" .empty addDecl
  let c2 ← DeclCache2.mk "#find: init trie" .empty SuffixTrie.addDecl
  pure ⟨c1, c2⟩

/-- The part of the index that includes the imported definitions, for example to be persisted and
distributed by `MathlibExtras.Find`.  -/
def Index.getCache (i : Index) : CoreM (NameRel × SuffixTrie) := do
  let r ← i.nameRelCache.getImported
  let t ← i.trieCache.getImported
  pure (r, t)

/-- Create an index from a cached value -/
def Index.mkFromCache (init : NameRel × SuffixTrie) : IO Index := do
  let c1 ← DeclCache2.mkFromCache .empty addDecl init.1
  let c2 ← DeclCache2.mkFromCache .empty SuffixTrie.addDecl init.2
  pure ⟨c1, c2⟩

/-- On-disk format for a cached `Index`: the Lake `depHash` of the root module
the index was built against (together with the index format version, see `indexKey`
in `Loogle.lean`), paired with the imported per-module data. It is checked on load so
that a stale index is detected and rejected. -/
abbrev PickledIndex : Type := String × NameRel × SuffixTrie

-- The turnstile term syntax (`⊢ T` / `|- T`) lives in `Loogle.Parsers`
-- as builtin term parsers so the kinds are available in any environment.
open Parser

/-- A variant of `Lean.Elab.Term.elabTerm` that does not complain for example
when a type class constraint has no instances.  -/
def elabTerm' (t : Term) (expectedType? : Option Expr) : TermElabM Expr := do
  withTheReader Term.Context ({ ·  with ignoreTCFailures := true, errToSorry := false }) do
    let e ← Term.elabTerm t expectedType?
    -- Resume any postponed elaboration steps (e.g. Mathlib's `⊆` elaborator
    -- postpones until it learns the operand type) without applying default
    -- instances. The latter is important so that generic patterns like
    -- `|- 0 ≤ ?a * ?a` are not specialized to `Nat`. We achieve this by
    -- forcing `tryPostpone*` to be a no-op via `withoutPostponing` and
    -- letting `synthesizeSyntheticMVars (postpone := .yes)` run only the
    -- resume step. We rely on `SavedContext` not capturing `mayPostpone`,
    -- so that `withoutPostponing` also takes effect inside `resumePostponed`.
    Term.withoutPostponing <|
      Term.synthesizeSyntheticMVars (postpone := .yes) (ignoreStuckTC := true)
    instantiateMVars e

/-!
## Generating suggestions for unresolvable names

For `#find` it is really helpful if, when the user entered a term with a name that cannot
be resolved, we use the name trie to see if it exists maybe in some qualified form. For
simple `ident` patterns, this is straight forward, but for expressions it is harder: The term
elaborator simply throws an unstructured expression.

So we’ll use the source reference from that exception, check if there is an `.ident` at tht position
in the source, check if the name there does not resolve in the environments, generate
possible suggestions, and re-assemble the syntax.

The following functions are rather hackish, maybe there can be a more principled approach.
-/

/-- Equality on `SourceInfo` -/
def SourceInfo.beq  : SourceInfo → SourceInfo → Bool
  | .original _ p1 _ p2, .original _ p3 _ p4
  | .original _ p1 _ p2, .synthetic p3 p4 _
  | .synthetic p1 p2 _, .synthetic p3 p4 _
  | .synthetic p1 p2 _, .original _ p3 _ p4
  => p1 == p3 && p2 == p4
  | _, _ => false


/-- Within the given `Syntax`, see if the `SourceInfo` points to an `.ident` -/
partial def findNameAt (needle : SourceInfo) : Syntax → Option Name
  | .node _ _ cs => cs.findSome? (findNameAt needle)
  | .ident si _ n _ =>
    if SourceInfo.beq needle si then
      .some n
    else
      .none
  | _ => .none

/-- Within the given `Syntax`, if the `SourceInfo` points to an `.ident`, replace the `Name` -/
partial def replaceIdentAt' (needle : SourceInfo) (new_name : Name) : Syntax → Syntax
  | .node si kind cs => .node si kind (cs.map (replaceIdentAt' needle new_name))
  | .ident si str n prs =>
    if SourceInfo.beq needle si then
      .ident si new_name.toString.toRawSubstring new_name []
    else
      .ident si str n prs
  | s => s

/-- Within the given `TSyntax`, if the `SourceInfo` points to an `.ident`, replace the `Name` -/
def replaceIdentAt {kind} (si : SourceInfo) (n : Name) : TSyntax kind → TSyntax kind
  | .mk s => .mk (replaceIdentAt' si n s)

/-- When a name cannot be resolved, see if we can find it in the trie with different
capitalisation (`galoisconnection` ↦ `GaloisConnection`) or under some namespace. The trie is
keyed by lowercase suffixes, so both lookups ignore capitalisation. Names that differ only in
capitalisation come first. -/
def resolveUnqualifiedName (index : Index) (n : Name) : MetaM (Array Name) := do
  let s := n.toString.toLower
  let (t₁, t₂) ← index.trieCache.get
  -- `findSuffix s` also returns names that merely end in `s`, such as `XGaloisConnection`.
  let recased := (t₁.findSuffix s ++ t₂.findSuffix s).filter (·.toString.toLower == s)
  let qualified := t₁.findSuffix ("." ++ s) ++ t₂.findSuffix ("." ++ s)
  -- A private name cannot be written in a query, so it is no use as a suggestion.
  let env ← getEnv
  let valid (n : Name) := env.contains n && !isPrivateName n
  return (← sortByModule id (fun _ => 0) (recased.filter valid)) ++
    (← sortByModule id (fun _ => 0) (qualified.filter valid))

/-- If any filter contains an unknown identifier at source position `needle`,
produce one alternative filter list per possible qualified name resolution. -/
def suggestQualifiedNames (index : Index) (needle : SourceInfo) (filters : Array Term) :
    MetaM (Array (Array Term)) := do
  let mut nameOpt : Option Name := none
  for filter in filters do
    if let some n := findNameAt needle filter.raw then
      nameOpt := some n
      break
  let some n := nameOpt | return #[]
  if (← getEnv).find? n |>.isSome then return #[]
  let names ← resolveUnqualifiedName index n
  return names.map fun suggName =>
    filters.map fun filter => ⟨replaceIdentAt' needle suggName filter.raw⟩

/-- If any filter is exactly an identifier whose source position matches
`needle`, return one variant per such match where the offending identifier
is replaced by a string-literal filter (so it becomes a name-fragment
search rather than a constant lookup). -/
def suggestQuoted (needle : SourceInfo) (filters : Array Term) : Array (Array Term) := Id.run do
  let mut results := #[]
  for (filter, i) in filters.zipIdx do
    if let .ident si _ name _ := filter.raw then
      if SourceInfo.beq needle si then
        let strFilter : Term := ⟨Syntax.mkStrLit (name.toString (escape := false))⟩
        results := results.push (filters.set! i strFilter)
  return results


/-!
## The core find tactic engine
-/

/-- The parsed and elaborated arguments to `#find`  -/
structure Arguments where
  /-- Identifiers to search for -/
  idents : Array Name
  /-- Lemma name substrings to search for -/
  namePats : Array String
  /-- Term patterns to search for. The boolean indicates conclusion patterns. -/
  terms : Array (Bool × Expr)
  /-- Extra messages arising from parsing -/
  parserMessage : MessageData

/-- Result of `find` -/
structure Result where
  /-- Statistical summary -/
  header : MessageData
  /-- Total number of matches -/
  count : Nat
  /-- Matching definition (with defining module, if imported)  -/
  hits : Array (ConstantInfo × Option Name)
  /-- Alternative suggestions, each one a full replacement filter list. -/
  suggestions : Array (Array Term)

/-- Negative result  of `find` -/
structure Failure where
  /-- Position of error message -/
  ref : Syntax
  /-- Error message -/
  message : MessageData
  /-- Alternative suggestions, each one a full replacement filter list. -/
  suggestions : Array (Array Term)

/-- Whether a constant is a theorem in the broad sense: its type is a proposition, so its value
is a proof. Besides `theorem`s and `lemma`s, this includes `Prop`-valued instances, axioms and
structure fields, constructors of inductive propositions, and `def`s of proposition type (such
as deprecated aliases).

Checking the type, not the kind of declaration, also matters because a `module` imports the
theorems of other modules as axioms. The kind still serves as a cheap first check. -/
def isProof (ci : ConstantInfo) : MetaM Bool := do
  if ci.isTheorem then return true
  isProp ci.type

/-- Joins `["a", "b", "c"]` to `"a, b or c"`. -/
def orList (xs : List String) : String :=
  match xs.reverse with
  | [] => ""
  | [x] => x
  | x :: rest => ", ".intercalate rest.reverse ++ " or " ++ x

/-- The kinds of declarations that search results can be restricted to. -/
inductive DeclKind where
  /-- Theorems in the broad sense of `isProof`. -/
  | «theorem»
  /-- Instances that are not theorems, i.e. carry data. -/
  | «instance»
  /-- Type classes. -/
  | «class»
  /-- Type formers in the sense of `isTypeFormer`: structures and inductive types, but also
  `def`s and `abbrev`s such as `Matrix` or `OrderDual`. -/
  | type
  /-- Everything else: functions, constructors, structure fields, predicates, … -/
  | definition
  deriving BEq, Inhabited, Repr

namespace DeclKind

/-- All kinds, in the order they are listed to the user. -/
def all : Array DeclKind := #[.«theorem», .«instance», .«class», .type, .definition]

/-- The name of the kind in the query protocol and in options. -/
def id : DeclKind → String
  | .«theorem» => "theorem"
  | .«instance» => "instance"
  | .«class» => "class"
  | .type => "type"
  | .definition => "definition"

/-- Parses the result of `DeclKind.id`. -/
def ofId? (s : String) : Option DeclKind := all.find? (·.id == s)

/-- The kind with an indefinite article, e.g. "a theorem". -/
def withArticle (k : DeclKind) : String :=
  (if k == .«instance» then "an " else "a ") ++ k.id

/-- The kind in plural, e.g. "theorems". -/
def plural : DeclKind → String
  | .«class» => "classes"
  | k => k.id ++ "s"

end DeclKind

/-- Whether a constant is a type former: its type is `Type u`, or a function type ending in
one, after unfolding reducible definitions. A codomain `Sort u` counts unless `u` is `0`, so
universe-polymorphic types like `PUnit` are type formers, but predicates (`Prop`-valued) are not.

This looks at the type, not the kind of declaration, because whether a type is introduced as a
`structure` (like `Set`) or as a `def` (like `Matrix`) is an implementation detail. -/
def isTypeFormer (ci : ConstantInfo) : MetaM Bool :=
  withReducible <| forallTelescopeReducing ci.type fun _ body => do
    match ← whnf body with
    | .sort l => return !l.normalize.isZero
    | _ => return false

/-- The kind of a declaration. Every declaration has exactly one kind, given by the first of
these that applies: it is a theorem (in the sense of `isProof`), an instance, a class, a type
(in the sense of `isTypeFormer`), or else a definition. In particular constructors and structure
fields are definitions (or theorems). -/
def declKind (ci : ConstantInfo) : MetaM DeclKind := do
  if ← isProof ci then return .«theorem»
  let env ← getEnv
  if isInstanceCore env ci.name then return .«instance»
  if isClass env ci.name then return .«class»
  if ← isTypeFormer ci then return .type
  return .definition

/-- Groups of libraries that search results can be restricted to, by the first component of the
name of the module that defines a declaration. -/
inductive Library where
  /-- `Init` and `Std`. -/
  | core
  /-- `Lean` and `Lake`, i.e. Lean's own implementation. -/
  | lean
  /-- `Batteries` -/
  | batteries
  /-- `Mathlib` -/
  | mathlib
  /-- Every other library. -/
  | other
  deriving BEq, Inhabited, Repr

namespace Library

/-- All library groups, in the order they are listed to the user. -/
def all : Array Library := #[.core, .lean, .batteries, .mathlib, .other]

/-- The name of the library group in the query protocol and in options. -/
def id : Library → String
  | .core => "core"
  | .lean => "lean"
  | .batteries => "batteries"
  | .mathlib => "mathlib"
  | .other => "other"

/-- Parses the result of `Library.id`. -/
def ofId? (s : String) : Option Library := all.find? (·.id == s)

/-- How the library group is described to the user. -/
def description : Library → String
  | .core => "Init/Std"
  | .lean => "Lean/Lake"
  | .batteries => "Batteries"
  | .mathlib => "Mathlib"
  | .other => "other libraries"

/-- The library group of a module. -/
def ofModule (mod : Name) : Library :=
  match mod.getRoot with
  | `Init | `Std => .core
  | `Lean | `Lake => .lean
  | `Batteries => .batteries
  | `Mathlib => .mathlib
  | _ => .other

end Library

/-- Settings that restrict which declarations `find` returns. -/
structure SearchSettings where
  /-- Kinds of declarations to leave out. -/
  excludedKinds : Array DeclKind := #[]
  /-- Libraries whose declarations are left out. Declarations of the current file are kept. -/
  excludedLibraries : Array Library := #[]
  /-- Include declarations marked `@[deprecated]`. -/
  includeDeprecated : Bool := false
  /-- Include private declarations (only those written by people are indexed). -/
  includePrivate : Bool := false
  deriving Inhabited, Repr

/-- Parses a comma-separated list of ids, such as `"theorem,instance"`, with `ofId?`. -/
def parseIdList {α} (what : String) (ofId? : String → Option α) (s : String) :
    Except String (Array α) := do
  let mut result := #[]
  for part in s.splitOn "," do
    let part := part.trimAscii.copy
    if part.isEmpty then continue
    let some x := ofId? part | throw s!"unknown {what} \"{part}\""
    result := result.push x
  return result

/-- The core of the `#find` engine with parsing/printing factored out, for
programmatic use (e.g. the loogle CLI). Filters are passed in as
already-parsed terms; the turnstile cases are detected by their syntax kind.

The `settings` restrict the result to some kinds of declarations and libraries, and say whether
deprecated and private declarations are included. Private declarations that are not asked for
are left out silently, as if they were not in the index; the other settings each add a line
to the header. If nothing is left, the header says how many deprecated or private declarations
would have matched.
The returned hits are those at positions `offset` to `offset + maxShown - 1` of the sorted
result (used for paging); `Result.count` is the total number of hits. -/
def find (index : Index) (filters : Array Term) (maxShown := 200)
    (settings : SearchSettings := {}) (offset := 0) :
    TermElabM (Except Failure Result) := do
  profileitM Exception "#find" (← getOptions) do
    let env ← getEnv
    let keepName (n : Name) : Bool := settings.includePrivate || !isPrivateName n
    let keepLibrary (n : Name) : Bool :=
      match env.getModuleIdxFor? n with
      | none => true -- defined in the current file
      | some mi =>
        let lib := Library.ofModule env.header.moduleNames[mi.toNat]!
        !settings.excludedLibraries.contains lib
    let keepConst (ci : ConstantInfo) : MetaM Bool := do
      unless settings.includeDeprecated || !Linter.isDeprecated env ci.name do return false
      unless keepLibrary ci.name do return false
      if settings.excludedKinds.isEmpty then return true
      return !settings.excludedKinds.contains (← declKind ci)
    let mut message := MessageData.nil
    let mut idents := #[]
    let mut namePats := #[]
    let mut terms := #[]
    try
      for arg in filters do
        match arg with
        | `(⊢ $s) | `(|- $s) => do
          let e ← elabTerm' s (some (mkSort (← mkFreshLevelMVar)))
          let t ← inferType e
          unless t.isSort do
            throwErrorAt s m!"Conclusion pattern is of type {t}, should be of type `Sort`"
          terms := terms.push (true, e)
        | `($ss:str) => do
          let str := Lean.TSyntax.getString ss
          if str = "" || str = "." then
            throwErrorAt ss "Name pattern is too general"
          namePats := namePats.push str
        | `($i:ident) => do
          let n := Lean.TSyntax.getId i
          if (← getEnv).contains n then
            idents := idents.push n
          else
            throwErrorAt i m!"unknown identifier '{n}'"
        | `(_) => do
          throwErrorAt arg ("Cannot search for _. " ++
            "Did you forget to put a term pattern in parentheses?")
        | _ => do
          let e ← elabTerm' arg none
          terms := terms.push (false, e)
    catch e => do
      let .error ref msg := e | throw e
      let suggestions1 := suggestQuoted (.fromRef ref) filters
      let suggestions2 ← suggestQualifiedNames index (.fromRef ref) filters
      return .error ⟨ref, msg, suggestions1 ++ suggestions2⟩

    -- Use the first filter as the syntactic anchor for error messages.
    let anchor : Syntax := if h : 0 < filters.size then (filters[0]'h).raw else .missing

    -- Collect set of names to query the index by
    let needles : NameSet :=
          {} |> idents.foldl NameSet.insert
             |> terms.foldl (fun s (_,t) => t.foldConsts s (flip NameSet.insert))
    -- `allIndexHits` also has the private hits that the settings leave out.
    let (indexHits, allIndexHits, remainingNamePats)  ← do
      if needles.isEmpty then do
        if namePats.isEmpty then
          return .error ⟨anchor, m!"Cannot search: No constants or name fragments in search pattern.",
            #[]⟩
        -- No constants in patterns, use trie
        let (t₁, t₂) ← index.trieCache.get
        let hitArrays := namePats.map fun s =>
          let all := t₁.find s ++ t₂.find s
          (s, all.filter keepName, all)
        -- If we have more than one name fragment pattern, use the one that returns the smallest
        -- array of names
        let hitArrays := hitArrays.qsort fun (_, a₁, _) (_, a₂, _) => a₁.size > a₂.size
        let (needle, hits, allHits) := hitArrays.back!
        if hits.size == 1 then
          message := message ++ m!"Found one declaration whose name contains \"{needle}\".\n"
        else
          message := message ++ m!"Found {hits.size} declarations whose name contains \"{needle}\".\n"
        let remainingNamePats := hitArrays.pop.map (·.1)
        pure (hits, allHits, remainingNamePats)
      else do
        -- Query the declaration cache
        let (m₁, m₂) ← index.nameRelCache.get
        let allHits := Loogle.TreeSet.intersects <| needles.toArray.map <| fun needle =>
          (Loogle.TreeSet.union (m₁.find needle) (m₂.find needle)).insert needle
        let hits := allHits.filter keepName

        let needlesList := .andList (needles.toList.map .ofConstName)
        if hits.size == 1 then
          message := message ++ m!"Found one declaration mentioning {needlesList}.\n"
        else
          message := message ++ m!"Found {hits.size} declarations mentioning {needlesList}.\n"
        pure (hits, allHits, namePats)

    -- Filter by name patterns
    let lowerPats := remainingNamePats.map String.toLower
    let nameMatches (n : Name) : Bool :=
      let lowerName := (privateToUserName n).toString.toLower
      lowerPats.all fun pat => (lowerName.find? pat).isSome
    let hits2 := indexHits.toArray.filter nameMatches
    unless (remainingNamePats.isEmpty) do
      let nameList := .andList <| namePats.toList.map fun s => m!"\"{s}\""
      if hits2.size == 1 then
        message := message ++ m!"Of these, one has a name containing {nameList}.\n"
      else
        message := message ++ m!"Of these, {hits2.size} have a name containing {nameList}.\n"

    -- Obtain ConstantInfos
    let hits3 := hits2.filterMap env.find?

    -- Apply the search settings. Done before pattern matching, which is expensive.
    let mut candidates := hits3
    unless settings.excludedKinds.isEmpty do
      let excluded := DeclKind.all.filter settings.excludedKinds.contains
      candidates ← candidates.filterM fun ci => return !excluded.contains (← declKind ci)
      if candidates.size == 1 then
        message := message ++
          m!"Of these, one is not {orList (excluded.toList.map (·.withArticle))}.\n"
      else
        message := message ++
          m!"Of these, {candidates.size} are not {orList (excluded.toList.map (·.plural))}.\n"
    unless settings.excludedLibraries.isEmpty do
      let excluded := Library.all.filter settings.excludedLibraries.contains
      candidates := candidates.filter (keepLibrary ·.name)
      let these := if candidates.size == 1 then "one is" else s!"{candidates.size} are"
      message := message ++
        m!"Of these, {these} not from {orList (excluded.toList.map (·.description))}.\n"
    unless settings.includeDeprecated do
      -- Deprecated declarations are left out by default, so only mention it if there were any.
      let before := candidates.size
      candidates := candidates.filter (!Linter.isDeprecated env ·.name)
      if candidates.size < before then
        let these := if candidates.size == 1 then "one is" else s!"{candidates.size} are"
        message := message ++ m!"Of these, {these} not deprecated.\n"

    -- Filter by term patterns
    let pats ← liftM <| terms.mapM fun (isConclusionPattern, t) =>
      if isConclusionPattern then
        matchConclusion t
      else
        matchAnywhere t
    let hits4 ← candidates.filterM fun ci => pats.allM (· ci)
    unless (pats.isEmpty) do
      if hits4.size == 1 then
        message := message ++ m!"Of these, one matches your pattern(s).\n"
      else
        message := message ++ m!"Of these, {hits4.size} match your pattern(s).\n"

    -- If nothing is left, say whether deprecated or private declarations would have matched:
    -- otherwise looking up a deprecated declaration by its name finds nothing, without a hint.
    if hits4.isEmpty && !(settings.includeDeprecated && settings.includePrivate) then
      let hiddenDeprecated (n : Name) := !settings.includeDeprecated && Linter.isDeprecated env n
      let hidden := allIndexHits.toArray.filter fun n =>
        (!keepName n || hiddenDeprecated n) && nameMatches n && keepLibrary n
      let hidden ← (hidden.filterMap env.find?).filterM fun ci => do
        if settings.excludedKinds.contains (← declKind ci) then return false
        pats.allM (· ci)
      unless hidden.isEmpty do
        let mut kinds := #[]
        if hidden.any (hiddenDeprecated ·.name) then kinds := kinds.push "deprecated"
        if hidden.any (!keepName ·.name) then kinds := kinds.push "private"
        let would := if hidden.size == 1 then "one" else s!"{hidden.size}"
        message := message ++
          m!"Including {" and ".intercalate kinds.toList} declarations would find {would}.\n"

    -- Sort by modindex and then by theorem size.
    let hits5 ← sortByModule' (·.name) (exprSize ·.type) hits4

    -- Apply offset and maxShown limit
    if offset == 0 then
      unless (hits5.size ≤ maxShown) do
        message := message ++ m!"Of these, only the first {maxShown} are shown.\n"
    else if offset < hits5.size then
      message := message ++
        m!"Of these, {offset + 1} to {min hits5.size (offset + maxShown)} are shown.\n"
    else
      message := message ++ m!"Of these, none are shown (offset {offset}).\n"
    let hits6 := hits5.extract offset (offset + maxShown)

    -- Resolve ModIndex to module name
    let hits7 := hits6.map fun (ci, mi) =>
      let modName : Option Name := do env.header.moduleNames[(← mi).toNat]!
      (ci, modName)

    -- If searching by names had hits, but searching by patterns does not,
    -- suggest search just by names, if that search has a hit that the settings keep.
    let mut suggestions := #[]
    -- Check `hits4`, not the current page: a page past the end is empty even if there are hits.
    if !needles.isEmpty && !indexHits.isEmpty && hits4.isEmpty then
      let namesOnlyHasHits ← indexHits.toArray.anyM fun n => do
        let some ci := env.find? n | return false
        keepConst ci
      if namesOnlyHasHits then
        let sugg : Array Term := needles.toArray.map fun n => ⟨Lean.mkIdent n⟩
        suggestions := suggestions.push sugg

    return .ok ⟨message, hits4.size, hits7, suggestions⟩

/-- Strip leading/trailing trivia from a `Syntax` tree so that
`PrettyPrinter.ppTerm` doesn't carry the user's comments or whitespace
into rendered suggestions. -/
partial def stripSourceInfo : Lean.Syntax → Lean.Syntax
  | .atom _ val => .atom .none val
  | .ident _ str val pre => .ident .none str val pre
  | .node _ kind args => .node .none kind (args.map stripSourceInfo)
  | s => s

/-- Render a list of `Term` filters back to a `"foo, bar"` string. Uses
`ppTerm` (a Lean builtin) for each filter, so it works in any environment
without depending on a category-specific formatter. -/
def renderFilters (filters : Array Term) : MetaM String := do
  let parts ← filters.mapM fun f => do
    let stripped : Term := ⟨stripSourceInfo f.raw⟩
    return (← Lean.PrettyPrinter.ppTerm stripped).pretty (width := 10000)
  return ", ".intercalate parts.toList
