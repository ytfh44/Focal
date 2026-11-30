# M-2 — DAG occurrence → vertex quotient (the `XE` boundary)

Status: impossibility result, witnesses, and boundary registration complete
(2026-11-30, ahead of trigger; round-2 corrections applied). This document
is the Done = ① deliverable for ROADMAP item M-2: the quotient construction
is shown **not to exist** under the stated laws — a documented
impossibility, not a construction. The law-ids are registered in
`docs/foundation.md` §3 (`L-XE-OCC`, `L-XE-VERTEX`, `L-XE-DIAG`) and
witnessed by the `prop_xe_*` properties in `test/Spec.hs`. No DAG or
quotient code ships in `focal-core`'s library (§0.2/§0.8); the instance and
all operations live on the test side, and the `XE` boundary note in
`README.md` and the conformance matrix now cite this verdict.

## 1. Setting

The zipper boundary (`README.md` "The DAG boundary") says it plainly:
`focusAt`/`fromZip` navigate by **occurrence path**, and when a subterm is
shared — a DAG vertex reached by two different paths — the two paths
produce different residuals. The open question M-2 asks is whether those
occurrence residuals can be **quotiented to vertices**: can a
`Focusing`-shaped split/plug with a first-class residual identify "the
subterm at vertex `v`" independently of which occurrence path reached it,
while still satisfying the stated laws (A-LENS: GP, PG, PP on the declared
domain, with the residual premise `c ∈ R(f)`)?

Two readings of "vertex" must be separated, because they are the same
question on different encodings:

- **Value trees with shared subterms** (the shipped `BinTree`/`Rose`
  encoding): "sharing" is structural — two occurrence paths lead to the
  same vertex iff their subterms are equal. This is the encoding the
  witnesses use; the argument only needs two occurrence paths whose
  plugs differ, which value trees already exhibit.
- **Pointer DAGs** (explicit node identity, e.g. a node table): the same
  obstruction applies — the residual still has to record *which*
  occurrence was plugged, because `plugF` rebuilds one occurrence, not
  the vertex. [unenforced conjecture: no pointer-DAG type exists
  in-repo, so this extension is argued by analogy, not proved — the
  value-tree proof below is the witnessed half.]

What the quotient would have to be: an equivalence on occurrence
residuals — or a residual type — under which the residuals of *all*
occurrence paths of one vertex are identified, such that the quotient
residual still supports a lawful `splitF`/`plugF`. The residual-identity
rule of `foundation.md` §5 applies: between independently chosen
residual representations the law layer's identity is **putback
equivalence**,

```
c1 ~ c2  ⇔  ∀ b. plugF f c1 b == plugF f c2 b
```

— "residual as geometry" and "residual as putback function" are
distinct, and the second is the quotient by `~`. So "quotient to
vertices" is well-formed exactly when all occurrence residuals of one
vertex are putback-equivalent. §3 shows they are not.

## 2. The occurrence focus is lawful — and path-sensitive

Test-side operations on `BinTree Int` (a value tree; the shared vertex
is a structurally equal subterm reached by two paths):

```haskell
occSplit :: [BinChild] -> BinTree Int -> Maybe (BinTree Int, [BinFrame Int])
occPlug :: [BinChild] -> BinTree Int -> BinTree Int -> BinTree Int
occPathsTo :: BinTree Int -> BinTree Int -> [[BinChild]]
plugAll   :: BinTree Int -> BinTree Int -> BinTree Int   -- vertex-global plug
```

`occSplit`/`occPlug` are thin wrappers over the shipped `focusAt`
instance: the residual is the frame stack of the occurrence path. The
positive half of the boundary is unchanged — occurrence focus is an
ordinary lawful `Focusing` (`focusAt`'s row in `conformance.md`):

- **`L-XE-OCC`** (occurrence residuals of one vertex are distinct and
  lawful). For a tree `Node u u` — the same subterm `u` at paths
  `[GoLeft]` and `[GoRight]` — both splits return focus `u`, GP
  rebuilds `t` through either residual, and the two residuals are
  syntactically different (`[LFrame u]` vs `[RFrame u]`). Witnesses:
  `prop_xe_occ_split`, `prop_xe_occ_gp`.

The residuals being *syntactically* different is the weak half; the
load-bearing half is §3.

## 3. The impossibility

**Statement.** There is no vertex-quotient residual for occurrence
focus on an occurrence-sensitive structure: no residual `c_v` —
depending only on the vertex, not on an occurrence path — can be
obtained as the putback-equivalence class of the vertex's occurrence
residuals (i.e. be putback-equivalent to each of them), because those
occurrence residuals are **pairwise not putback-equivalent**. (A
path-independent residual *with a different putback* does exist on a
restricted domain — the diagonal focus below — but it is not a
quotient of the occurrence residuals.) The
putback-equivalence quotient of occurrence residuals therefore has one
class per occurrence path, never one class per vertex.

**Proof.** Let `t` be occurrence-sensitive: it has a vertex `u`
reached by two distinct paths `p1 ≠ p2`, and let `b` be a replacement
with `b ≠ u` (e.g. a leaf label outside `u`'s root label). Write
`c1`, `c2` for the frame-stack residuals of `p1`, `p2` in `t`.

*Step 1 — the two occurrence paths are incomparable, and the two
occurrence plugs differ.* In a finite tree an occurrence of `u` cannot
lie strictly inside another occurrence of `u`, since a term is not a
proper subterm of itself; hence `p1` and `p2` are incomparable (no
path is a prefix of the other) and each names a disjoint position of
`t`. `plugF f c1 b` rebuilds `t` with `b` at occurrence `p1` only;
`plugF f c2 b` rebuilds `t` with `b` at occurrence `p2` only. Because
the paths are incomparable, each plug leaves the *other* occurrence
untouched: `plugF f c1 b` still has `u` at `p2`'s position while
`plugF f c2 b` has `b` there, and vice versa. Since `b ≠ u` and the
rest of `t` is identical, `plugF f c1 b ≠ plugF f c2 b` as trees.
(For value trees this is literal `Eq` inequality of `BinTree`; for
pointer DAGs it is inequality of the node tables — the untouched
occurrence still points at the old vertex.) [The pointer-DAG reading
is a conjecture by analogy — see §1.] Hence `c1 ≁ c2` under putback
equivalence: **no residual can be putback-equivalent to both**, because
putback equivalence is equality of the putback functions
`plugF f c ·`.

*Step 2 — a vertex residual would have to be putback-equivalent to
both.* Suppose a quotient residual `c_v` represents vertex `u`:
whatever information it carries must be a function of the vertex alone
(path-independent), so `plugF g c_v` is a single putback function. For
`g` to satisfy GP at the `p1` occurrence it must rebuild `t` when fed
the focus `u` — i.e. its putback must agree with `plugF f c1` on the
relevant inputs; for the `p2` occurrence it must agree with
`plugF f c2`. But `plugF f c1 · ≠ plugF f c2 ·` (Step 1), so no single
putback function agrees with both. Equivalently: the only
path-independent vertex-global reading — "update every occurrence of
`u`" — is a *different operation* (§4), and it is **not** a quotient of
the occurrence residuals: its residual (the path set, or the source
plus path set) is not putback-equivalent to `c1` or `c2`, witnessed by
`prop_xe_diag_notputback`. An earlier draft of this note claimed the
vertex-global plug "fails PG"; that was wrong — on its lawful domain
`D` (below) GP, PG and PP all hold (`L-XE-DIAG`). What fails is the
*quotient* claim, not the laws.

*Step 3 — the escape routes are already priced.* A residual that keeps
all occurrence paths is not a quotient — it is the occurrence residual
with extra bookkeeping (the diagonal focus of §4 is exactly this, and
it is a separate `Focusing`, not an equivalence class of occurrence
residuals). A residual that keeps one canonical path is just
occurrence focus with a chosen representative. Neither identifies
occurrences with vertices; the first keeps them distinct, the second
picks one.

**Corollary (registered boundary).** Under A-LENS, occurrence focus
and vertex focus are different `Focusing`s with different residuals
and different putback functions; the quotient "occurrence → vertex"
does not exist as a residual re-representation. What exists is the
putback-function quotient of §1 — which, on occurrence-sensitive
structures, has one class per occurrence path, not per vertex.

**The diagonal focus (`L-XE-DIAG`).** The vertex-global focus does
exist — as a *different* `Focusing`, not as a quotient. On the
diagonal domain `D = { Node u u }` (value trees whose two children are
equal — the sharing-preserving fragment `genBinWithDup` generates),
`diagFocus` splits `Node u u` to `(u, (source, path set))` where the
path set is the occurrence paths of `u` — always `[[GoLeft],[GoRight]]`
on `D` — and plugs by writing the replacement at *every* path of the
stored set. GP, PG and PP all hold on `D` (`prop_xe_diag_gp`,
`prop_xe_diag_pg`, `prop_xe_diag_pp`), and its residual is provably not
putback-equivalent to either occurrence residual
(`prop_xe_diag_notputback`). Off `D` the split is degenerate and no
law is claimed (none is witnessed there). This is the honest positive content of M-2: vertex-global
update is lawful, but it is a separate focus on a restricted domain —
not a quotient of occurrence residuals.

## 4. Witnesses (test side, `test/Spec.hs`)

| property | law-id | statement |
|---|---|---|
| `prop_xe_occ_split` | `L-XE-OCC` | on `Node u u`, the two occurrence splits return the same focus `u`, different residuals, and each GP-rebuilds `t` |
| `prop_xe_occ_gp` | `L-XE-OCC` | generated shared trees: both occurrence paths split to equal foci, and plugging the focus back through either residual rebuilds `t` |
| `prop_xe_vertex_diverges` | `L-XE-VERTEX` | `occPlug` at `p1`, at `p2`, and `plugAll` (every occurrence) are three pairwise-distinct results for a fresh `b` — the vertex-global plug is not any occurrence plug |
| `prop_xe_diag_notputback` | `L-XE-DIAG` | the diagonal plug (`diagFocus`: write `b` at every path of the stored path set) differs from each single-occurrence plug — the diagonal residual is not putback-equivalent to an occurrence residual |
| `prop_xe_diag_gp` | `L-XE-DIAG` | diagonal GP on `D`: plugging the split focus back rebuilds `Node u u` |
| `prop_xe_diag_pg` | `L-XE-DIAG` | diagonal PG on `D`: after the plug every occurrence holds `b`, so re-splitting reads `b` as the focus |
| `prop_xe_diag_pp` | `L-XE-DIAG` | diagonal PP on `D`: the re-derived residual (same path set) plugs identically for any `b2` |

The impossibility is thus witnessed both ways the task allows: the
proof of §3 is complete and explicit (no "it is easy to see"), and the
`prop_xe_*` properties pin the concrete counterexample behavior on the
shipped `BinTree`/`focusAt` surface. `b`/`b2` in the `L-XE-DIAG`
properties are generated independently (`forAll arbitrary`), and every
`prop_xe_*` property fails loudly (`counterexample`) rather than
passing vacuously if a generated path were absent — on `genBinWithDup`
trees both occurrence paths always exist.

## 5. What this does and does not close

- **Closed:** the `XE` boundary is no longer "documented boundary,
  open question" — it is a registered impossibility with law-ids,
  witnesses, and the conformance row updated. A future shared-subterm
  traversal (the trigger) inherits the verdict: vertex-indexed residuals
  obtained as a quotient of occurrence residuals are outside A-LENS;
  multi-occurrence updates belong to the M-1 merge machinery or a new
  rung, not to a quotient of `focusAt` residuals.
- **Not claimed:** that vertex focus is impossible *in general* —
  [unenforced conjecture / registered gap] a DAG type with explicit
  vertex identity is *expected* to carry a lawful vertex-indexed
  `Focusing` (its residual would be "the whole DAG with a hole at
  vertex `v`", occurrence-free by construction), but no such type
  exists in-repo, so this is a conjecture about a hypothetical
  interface, not a witnessed fact. What *is* proved and witnessed is
  narrower and sufficient: the vertex-global focus cannot be obtained
  as a quotient of occurrence-path residuals under the stated laws —
  and on the value-tree encoding it exists only as the separate
  diagonal `Focusing` of §3 (`L-XE-DIAG`), lawful on `D = { Node u u }`.
- **Not claimed:** commutation or merge of occurrence edits — that is
  M-1's `L-MF-*` territory on lists; on trees the analogue is open.
