# A queue equation with a fifth-order unknown

**[Order-five reduction](result.md) for [issue 5](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/5).**
There is a single unknown X, one atom, no rigid input symbols and the
target `λf x. f (f x)`. For each finite binary
[controller](../undecidability/AdvQueueMachine.lean#L338),
[the reduction](QFEquation.lean) equates acceptance with solvability
under arbitrary legal replacements.
The positive witnesses are closed and pure.

A write binds a name. A read uses an old name. For example, after
writing 0 and 1 the two reads must use names 0 and 1, in that order.
The read list `0 1 0` has the right first visits but repeats a name.
A [word calculation](word.md) gives it score two instead of one.
It works by calling the same child again with functions that contain
parts of the answer. The [closed-register obstruction](README.md)
does not permit these calls.

The unknown could put operations inside its arguments, or jump past
some moves by referring to older variables. The [extraction](fields.md)
checks four unary fields separately, checks that they make the same
jumps, then deletes the skipped moves. It also checks what the reads
can see. No claim of syntactic uniqueness is needed.

## Finite instructions

Start with a controller with m states, a start, final states and a
total next state for each put and get of each bit. There is at least
one state. A run starts with an empty queue, a get takes a matching
bit from the front and a put adds a bit to the back. A stop needs a
final state and an empty queue. The choices of actions are free.

Add bits p and r to each state, initially both zero. Toggle p on a
put and r on a get. A state colour is the whole augmented state. A
data colour is a bit and a parity, disjoint from state colours. List
the following instructions for each augmented state q.

| Instruction | Expected colours of its references, in order | Fresh colours, in order |
| --- | --- | --- |
| Put b | q | next state, data (b,p) |
| Get b | q, data (b,r) | next state |
| Stop, if q is final | q | none |

Use the current parities for the data colours, before the toggle.
The initial state colour is bound once, before any instruction.

## Types and notation

```text
D = o → o
B = o → o → o
C = D → D
K(n) = D⁴ → Bⁿ → o
S(t,n) = D⁴ → Bᵗ → K(n) → o
E = D⁴ → B → o
Y = (one S(t,n) per move, one E per stop) → D⁴ → B → o
```

All lists denote successive curried arguments. The numbers t and n
count references and fresh colours. A move is a put or a get.
There are 16m moves and at most 4m stops. The four fields are
`a,g,d,s`. Write `u` for four unary arguments, `v` for the list
of B arguments and `k` for the child of a move. For each row give
definitions of `S u v k` and `E u v` and of the initial fields and tag.
These are templates expanded separately for the indicated instructions.
They may mention the two fresh variables f and x of that row.
The row is the closed context with one hole X

```text
λf x. X (operations in the fixed list order) (initial fields) (initial tag).
```

Here f has type D and x has type o. In particular k takes **no**
ground endpoint. Write `I = λz.z`, `K[y] = λz.y`, `bad = f(f(f x))`.
An omitted field or tag in a call to k or at the root always means
the constant function of its arity returning bad. Write `k[i:=h]`
for one such call, with only field i changed. Each assignment applies
to one call. Let `L,R` be the first and second projections at B.

## Structural rows

1. **Spine.** Use `S u v k = k[]` and `E u v = f x`.
2. **Fields.** For each field i use these rows. The middle column
   gives the initial value of i.

| Row | Root i | S u v k | E u v |
| --- | --- | --- | --- |
| Charge | I | `k[i:=uᵢ]` | `f (uᵢ x)` |
| Count | f | `k[i:=uᵢ]` | `uᵢ x` |
| First | `K[f x]` | `k[i:=K[uᵢ bad]]` | `uᵢ bad` |
| Copy | f | `k[i:=K[k[i:=uᵢ]]]` | `uᵢ x` |

3. **Pairs.** For each ordered pair of distinct fields j,i set both
   to I at the root and use

```text
S u v k = k[j:=K[k[j:=uⱼ,i:=uᵢ]]]
E u v   = uⱼ (uᵢ (f x)).
```

4. **Paths of a reference.** For each c in `a,g` and each projection
   P in `L,R` set c to I and all tags to P, including at the root.
   Define `V(v,y)` by folding the references right to left over y.
   A reference t wraps the rest z as `t z bad` for L and `t bad z`
   for R. Then use

```text
S u v k = k[c:=λz. u_c (V(v,z)), tags:=P]
E u v   = f (u_c (V(v,x))).
```

5. **Scope.** Set a to I and the initial tag to L. With V for L use

```text
S u v k = k[a:=K[u_a (V(v, k[a:=I,tags:=L]))]]
E u v   = u_a (V(v, f x)).
```

In the first call to k in this last row its fresh tags all give bad.
It receives projections only on reentry. The same distinction will
be used for the actual queue checks.

## Word rows

Use one row for all colours, one for each sort (states or data)
and one for each individual colour. A binder is selected if its
fresh colour belongs to the row. A reference is selected if its
**expected** colour belongs to the row. For each list v let `W(v,y)`
wrap each selected reference t around the remaining result z as
`t z z`, earlier references outside later ones.

A word computation takes `g,d,s : D` and returns o. The x used below
is always the private x of the row. For one fresh tag and a callback
h taking the tag and returning a word computation, define `Bind h`
as follows, using the colour at that binding. Let `T(p) = λl r. p l`.
An unselected binder returns `h (T(I))`. Otherwise put
`b p = h (T(p))` and use

```text
Bind h g d s = b g' I (K[d rest]) I
  before y   = b s (K[y]) (K[y]) I
  both y     = b before I (K[y]) I
  rest       = b I I I both
```

Set g' to I in the all-colours row and to g elsewhere.
This is a nonrecursive expression, expanded by substitution.
For a list of fresh colours let `Binds` nest these binders in the
listed order, first outside. If the list is empty, use the supplied
word computation. At a move with fresh list N define

```text
H tags g d s = k[a:=I,g:=g,d:=d,s:=s,tags:=tags]
S u v k      = k[a:=K[u_a (W(v, Binds(N,H) u_g u_d u_s))]]
E u v        = u_a (W(v, u_d (u_s x))).
```

The initial call itself is inside the binder for the initial state
colour. More precisely the body under `λf x` is

```text
Bind (λp g d s. X (operations) I g d s p) I I f.
```

This last description overrides the simple initial call template.
If the binder is expanded directly it copies that call a finite
number of times. The [Lean term](QFEquation.lean) shares the call.
It applies a closed root template to f, x and `X (operations)` of type K(1).
Inside each [Bind](QFCalls.lean), the shared callback takes a
unary marker p, followed by g,d,s. It supplies T(p) as the tag.
The occurrence count refers to this printed syntax. Expanding
the sharing redexes can copy occurrences.

## One equation and order

Combine the rows by Church multiplication `λm n f. m (n f)`, starting
with two. Use the product as the left side against Church two. There
is no lambda binding X. All uses are of the same unknown.

A row after substitution has long body either `fⁿ x` or a string of
f's ending at a rigid head (including an extra free parameter).
Represent each as a unary word acting on a fresh endpoint. A pure
numeral composes by iteration. A row with a rigid end cannot give
a numeral in a successful product. More explicitly, in a right fold
`mul row tail` ending at two, a row with a rigid end either keeps that
end or a call to a rigid-ended tail introduces another rigid end.
A numeral row of length zero gives zero, and a positive numeral row
iterates the tail. A zero suffix can only give zero or a rigid end
farther out. Thus success is equivalent to every row giving one.
Use this right fold throughout.

Counting o as one, D and B have order two, C, E and K(n) have order
three, S(t,n) has order four and Y has order five. Expand every
template without binding X. Ground, field and tag parameters have
orders at most two. The move lambdas bind k of order three. Inlining
the binder and product definitions, or binding their displayed
callbacks of order at most three, costs at most four. Thus the
maximum subterm orders of the left side and target are **5 and 3**,
even before reduction. The complete pure witnesses below have
maximum **5**. The converse places no order bound on subterms of
the replacement.

## A pure witness

Abstract the listed operations, four initial fields and initial tag.
Given an accepting run, at each instruction use the corresponding
operation with all four current fields and literal references to the
current state and, at a get, the oldest pending data tag. Use a
child abstracting the four new fields and new tags and continuing
with the run. At the end use the matching stop. Every argument is
in scope. The structure rows give one by direct substitution. In
the Copy and Pairs rows the fresh first field of interest occurs
exactly once at the start of the child's answer. In Scope and the
word rows the same holds for a. The first call therefore restarts
the child with the desired arguments. The [word proof](word.md)
gives one in all remaining rows.

For the converse see [the proof guide](extraction.md). For the effective
printer and the consequence for decision procedures see [the machine
argument](machine.md).
