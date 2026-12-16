# Two unary branches for one binary slot

**Draft sufficient bound at J.** One fixed replacement handles
**208 of 285** joint productive dark supplies with one binary and
one unary slot. It works simultaneously for *any list* of these
supplies. Among the 170 with a [forced change of branch](catalogue.md),
140 pass. A small failure of the replacement appears below.
This is an ordinary mathematical argument with a finite check.
It uses the earlier [unary calculation](colours.md) and
[bounded promotion](promote.md). There is no Lean check or
independent review of this draft.

## 1. A sufficient condition for a bound

Use one atom o of order one, arrow order `max(1+domain order, range order)`,
αβη equality and simultaneous capture-free substitution. Write

```text
S = o → o        P = o → o → o         I = λx:o.x
C = P → S → o    Y = C → o             J = λg:S→o. g I .
```

S and P have order two, C three, Y and J four. The unknown has
order at most five. Use the [preparation and two-level order](rows.md).
On one prepared list we seek a common body with free leading
parameters and the ground spare b. It must give `g I` before
and p inside, with neither g nor p in its own syntax. Darken each
supply by replacing g by `λv.b` and p by b, as appropriate.

Allow unrestricted globals of order at most three and any
order-four globals whose callbacks have just unary and ground
slots. For the other order-four globals y require the following.

* Choose, once per y, finitely many additional leading symbols
  of those unrestricted types, implemented by terms on the
  original globals and b. They introduce no access to g or p.
* Give a replacement of y's type using only unrestricted
  symbols (including the additions) and b. On the **dark**
  input of each request the replacement must dominate y on
  all denotable argument tuples at its level and later levels.
  Domination means preserving every hit.

Use the same implementations and replacement throughout the list.
The condition on a given finite proposal is decidable by
[finite tables](rows.md#2-computing-the-finite-data). The order
of the types being tested is at most four. If a symbol depends
on several globals, use their simultaneous dark assignment in
the test.

**Lemma.** This gives a computable sufficient bound on simultaneous
local returns. It suffices to keep at most n written applications
of the restricted globals in an extended answer for n requests.

Indeed extend the language with the new symbols assigned their
implementations. This preserves existence in both directions by
expansion. Apply the [price argument](replacement.md) with default
prices also on the unrestricted order-four symbols. For precision,
interpret o as the naturals and arrows by monotone functions.
For `T = T₁ → ... → Tₖ → o` set

```text
e_T(u₁,...,uₖ) = 1 + Σ size_Tᵢ(uᵢ)      size_T(v) = v(e_T₁,...,e_Tₖ) .
```

Charge each restricted global its default e plus the value of
its replacement on defaults, pointwise. Implementations are
not expanded for prices. The value of a successful long body
can be minimized in the naturals. Replacing one restricted
occurrence strictly decreases that value. It decreases pointwise
at the edited head on all arguments. At enclosing applications
there is a weak decrease by monotonicity, strict on defaults of
the local binders because the default summand charges each
argument at those very defaults. Normalization preserves value.
Thus the replacement can copy the callback and all the syntax
below it.

At each request [tag the sources](tokens.md#1-marking-a-source)
separately by **written occurrence**, including occurrences of
new symbols. The ground answer has one surviving tag. If more
than n restricted occurrences remain, choose one never tagged
in the result. At this occurrence alone darken its supplied
term in the tagged conversion. The answer survives even if
the occurrence was copied. Substitute the replacement using
the dark assignment. The comparison holds under all the
surrounding binders by the two-level order. Restoring the
supplies in the replacement only improves them. All other
occurrences have their original values. This gives a cheaper
success on the whole list, a contradiction.

The unrestricted symbols fit the [unary syntax](colours.md#3-a-finite-list-of-operations-for-the-syntax).
Charge one promotion to each remaining restricted application
and run the [finite calculation](promote.md) with budget n on
each path. On success print its answer, expand the symbols and
normalize. Run the [single-source rules](tokens.md) on that
finite answer, keeping a successful tree, and return its largest
number of simultaneous local returns. On rejection return zero.
This computes a sufficient bound in the **original** language.
The price minimum itself need never be computed.

As in [the prefix reduction](uniform.md#1-scope-and-the-spare),
allow b for open substitution. For closed pure substitution check
inhabitation of the original type and use a long inhabitant's body
in place of b at the end. This works by monotonicity. Take the
maximum over finite preparation choices for repeated and nested
inputs when the sufficient condition applies throughout.


## 2. Three new symbols

At `y : Y` introduce these implementations. Subscripts 1 and 2
denote left and right. Capital F and lower-case f are binary.
H,h are unary. Use fresh variables in every abstraction.

```text
B_y(U,V) = y (λF H. F (U H) (V H))

P_y(l,r) = y (λf h. f l r)
w₁(H,h)  = P_y(H (h b), h (H b))
w₂(H,h)  = P_y(h (H b), H (h b))

D₁_y(H,m) = y (λf h. m (λz. f z (w₁(H,h))) h)
D₂_y(H,m) = y (λf h. m (λz. f (w₂(H,h)) z) h) .
```

P_y and the w's are abbreviations within the D's. B has two
arguments of type `S → o`. The D's take `S` and `S → S → o`.
These three symbols have order four and their callbacks bind
only unary and ground variables. Take the replacement `λc. E_y(c)`
where

```text
m₁(c)  = λv h. c (λl r. v l) h
m₂(c)  = λv h. c (λl r. v r) h
E_y(c) = B_y(λH. D₁_y(H,m₁(c)), λH. D₂_y(H,m₂(c))) .
```

The outer binary choice determines which input to the binary
slot can be passed through the inner unary v. If the inner
binary choice differs, v is constant. The order of H and h in
that constant matters. The dark probe P_y picks an order that
can differ from one request to another. Neither m sees a new
binary variable.

## 3. Checking the criterion

Use the [joint catalogue](catalogue.md#2-joint-calculation-at-the-two-levels).
For a dark y, P_y on two fresh ground names is a projection
or b. Call the result L, R or D. Compute a second direction
in the same way on `y (λf h. h (f l r))`. Each direction takes
just two inside tests by setting one name to p and the other
to b, in both orders.

Here is the finite calculation for E on one positive pair y,c.
The application tables of y have 45 before inputs and 24 inside
inputs. Read the table of y at the outer callback. Construct
the latter pointwise on F,H at the appropriate levels.

1. At a constant F take its constant. At projection F to i,
   read the table of y again on the inner callback in branch i.
2. In this callback at f,h evaluate c with h unchanged. Use f
   unchanged if constant or projecting to i. Otherwise supply
   the binary constant at wᵢ(H,h). To compute this ground value
   apply H outside h to b if P_y projects to i, h outside H
   for the other projection and return b for D.
3. A before callback includes its shifted part. In a shifted
   inner query shift the older H if it came from before. Shift
   c whenever the starting point was before and the reading
   is inside. Projections persist and both before constants
   become misses. In a query starting inside, use c as it is.

These are direct applications of the formula, so all callback
tables used as lookup keys are denotable. Check only successes
of y on the original c, since other pairs impose no condition.
Require success at every such c at both levels. The constant
supply at b passes vacuously. The productive supplies give the
following counts.

| P_y | Second direction | Pass | Fail |
|---|---|---:|---:|
| D | any | 0 | 11 |
| L or R | D | 80 | 0 |
| L or R | same | 98 | 0 |
| L or R | opposite | 30 | 66 |

Of the 115 passing the [path test](ray.md), 68 pass here.
Of the other 170, 140 pass here. One can use this formula on
any number of different Y globals. It suffices that all their
dark supplies pass. A successful test with another replacement
on *one* request does not justify mixing the replacements at
that global.

## 4. Small tests and limits

Write `K a = λz:o.a`.

* `y c = c L (K (c R (K b)))` passes. Its directions are L
  and D. At `c = λf h. f (h b) (g I)` the L choice needs h
  to return the other branch. Deleting `h b` in favour of b
  loses the answer. Both y and E give `g I` here.
* `y c = c L (K (c R I))` fails. Its directions are L and R.
  Take `c = λf h. h (g (λx. f b x))`. Then `y c = c R I = g I`.
  The outer call of E selects branch 1. In D₁ the inner call on
  R,I gives c a constant binary function. Beneath g it cannot
  return the fresh x. Thus E misses, whatever the value of w₁.

Run `python3 -B arms.py`. The [check](arms.py) compares the
lookup with evaluation of the actual typed terms on all 4,180
before and 2,929 inside positive pairs using [three checks](support.py),
including head reduction and long normalization. It checks the
two examples directly. The counts concern supplied functions.
They count neither solvable lists nor minimum solution sizes.

The second failure shows why turning one branch into a constant
can cost a projection **under** g. It does not exclude a different
uniform expression, a solution using earlier slots, or an
unrestricted [prefix bound](uniform.md).
