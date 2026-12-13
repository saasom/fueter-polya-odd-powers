# Odd powers over the rationals and the quadratic Fueter–Pólya theorem

When can a polynomial encode a pair of numbers without collisions? Over the rationals, a family of homogeneous polynomials works for all sufficiently large odd degrees. On the natural quadrant, requiring every natural number to occur exactly once determines the polynomial in degree at most two.

[Lean statements](FueterPolyaKO/Challenge.lean) · [Proofs](FueterPolyaKO/Solution.lean) · [Comparator](comparator.json) · [Metadata and references](formalization.yaml)

## Four statements checked together

**Eventual injectivity.** Fix positive integers $a,b$ with $b/a \notin \{1/2,1,2\}$. There exists a natural number $N_0$ depending on the weights such that for every odd natural number $n\ge N_0$ the map

$$
\mathbb Q^2 \longrightarrow \mathbb Q, \qquad (x,y) \longmapsto ax^n+by^n
$$

is injective. This includes both axes. [Solution.lean](FueterPolyaKO/Solution.lean) proves `odd_power_weighted_eventually_injective` and specializes it to $x^n+3y^n$ in `odd_power_eventually_injective`. Neither theorem asserts surjectivity.

**Quadratic uniqueness.** Let $p\in\mathbb R[X,Y]$ have total degree at most two. If its values on $\mathbb N^2$ agree with a bijection onto $\mathbb N$ (including zero), then

$$
2p=(X+Y)^2+3X+Y \quad\text{or}\quad 2p=(X+Y)^2+X+3Y.
$$

[Quadratic.lean](FueterPolyaKO/Quadratic.lean) proves `quadratic_pairing_unique` as an identity of polynomials. This is the uniqueness direction of the classical theorem. The module and its dependencies use Mathlib alone.

**A separate splitting lemma.** For $n\ge2$ and nonzero integers $x,u,v$ with $\gcd(x,u,v)=1$ and $x^n=u^n+3v^n$, [Split.lean](FueterPolyaKO/Split.lean) proves `split_three_admissible`. The tuple $(x^n,-u^n,-2v^n,-v^n)$ has nonzero entries, gcd one, sum zero and no vanishing nonempty proper subsum. This works for both parities. The repeated base preserves primitivity, and the 2-adic valuation excludes equality of an absolute $n$th power with twice another nonzero absolute $n$th power.

## How the proofs work

### One height bound for three kinds of collision

[Solution.lean](FueterPolyaKO/Solution.lean) clears the four rational denominators together. A collision becomes $a(x^n-u^n)=b(v^n-y^n)$ over the integers. The proof uses [the four-term upper theorem](https://github.com/saasom/browkin-brzezinski-n4/blob/5d8cf0c211f3430ee250f956b36c933056b75299/BrowkinN4Solution.lean) with $\eta=1/4$. This is a proved Lean dependency. Its proof uses the OAI development documented in the [dependency’s source notices](https://github.com/saasom/browkin-brzezinski-n4/blob/5d8cf0c211f3430ee250f956b36c933056b75299/THIRD_PARTY_NOTICES.md).

For a four-term zero sum with fixed nonzero coefficients $c_i$, nonzero bases and no proper nonempty zero subsum, divide the bases by their gcd to get $z_i$. Write $K=\prod_i |c_i|$ and $M=\max_i |z_i|$. The gcd of the terms $c_i z_i^n$ divides $K$. Divide by this gcd to obtain a primitive tuple $w$. Its largest absolute entry is at least $M^n/K$, while the radical of its product is at most $KM^4$. Applying the height bound to $w$ gives

$$
(n-13)\log M \le \tfrac{17}{4}\log K+C.
$$

For sufficiently large $n$, this forces $M=1$. Thus all original powers have the same absolute value. See [Bounds](FueterPolyaKO/Bounds.lean) and [Rigidity](FueterPolyaKO/Rigidity.lean).

[Collision.lean](FueterPolyaKO/Collision.lean) combines finitely many such thresholds.

* In a two-term equality of nonzero absolute weighted powers, repeat one side three times and triple the other. Rigidity forces equality of the weights.
* For a three-term equality, double the relation and split the singleton side equally. A cross-cancellation would force one weight to be twice the other by the two-term argument. Rigidity then forces the remaining difference to vanish or yields that same forbidden cancellation. This treats the axes without using the separate splitting lemma.
* With four nonzero terms, a vanishing difference forces both differences to vanish. Otherwise the two-term argument excludes cross-cancellation. Rigidity forces opposite powers within each difference, giving a forbidden two-term equality after cancelling two.

Finally, odd powers are strictly increasing on the integers, and the common denominator is nonzero.

### Quadratic pairings

Values at the six lattice points with coordinate sum at most two give integral coefficients for $2p=ax^2+2bxy+cy^2+dx+ey+f$. [Gradient](FueterPolyaKO/Gradient.lean) rules out integral tangents that would give distinct symmetric points of equal value. Moving the midpoint along a ray forces $ac=b^2$ and, with nonnegativity, $a,b,c>0$. [Counting](FueterPolyaKO/Counting.lean) shows that if $a\ge2$, the preimages of an initial interval, their reflections and a vacant corner would together exceed the capacity of a lattice square. Exchanging coordinates gives $a=c=1$, hence $b=1$. [Diagonal](FueterPolyaKO/Diagonal.lean) compares consecutive diagonals and uses attainment of zero and one to fix the remaining coefficients.

## Scope and prior work

[Cornelissen, Remarque 10](https://webspace.science.uu.nl/~corne102/docs/abc.pdf) records the implication from generalized abc to eventual injectivity for weights 1 and 3, crediting Zagier’s suggestion in response to Friedman. See also [Poonen, Remark 1.7](https://math.mit.edu/~poonen/papers/QQ.pdf) and [Browkin and Brzeziński](https://doi.org/10.1090/S0025-5718-1994-1218341-2). Priority for the general weighted result is unknown. The threshold here is existential. We do not certify either numerical cutoff in [Levent Alpöge’s 7 December 2026 statements](https://alpo.ge/statements_only.tar.gz), including the six iterations of $z\mapsto 2^z$ starting at 421.

The quadratic theorem goes back to [Fueter and Pólya (1923)](https://ngzh.ch/wp-content/uploads/2024/07/68_14.pdf). Other proofs include those of [Lew and Rosenberg (1978)](https://www.sciencedirect.com/science/article/pii/0022314X78900355) and [Vsemirnov (2001)](https://www.mathnet.ru/eng/aa960). We make no priority claim.

The following additional Mathlib-only reductions build locally and are outside the four Comparator statements. Their hypotheses remain explicit.

* [Sector](FueterPolyaKO/Sector.lean) proves `pairing_unique_of_sector` assuming all polynomial packings of angular sectors have degree two.
* [Reductions](FueterPolyaKO/Reductions.lean) proves `not_onto_nat_of_few_if_below` under a value-counting bound for rational polynomials bounded below on the integer plane.
* [Sections](FueterPolyaKO/Sections.lean) proves `no_int_pairing_of_sections` assuming coverage of the integers implies a polynomial section along a progression of powers of degree $2^k$.
* [Rational](FueterPolyaKO/Rational.lean) proves `no_partial_section` for injective polynomials on the rational plane. A rational formula for the first coordinate of a preimage outside finitely many target values is impossible. The theorem `no_rat_pairing_of_sections` assumes such a formula exists for every polynomial bijection.

## Verification and credit

Use Lean 4.35.0 with the [pinned manifest](lake-manifest.json). From the repository root run

```sh
lake --wfail build
lake comparator
```

The second command requires a platform with Lake’s sandbox support. The [manual GitHub Actions workflow](.github/workflows/palomar-preflight.yml) runs full mechanical preflight. The Mathlib-only Challenge has four private specification axioms used solely to state comparison targets. Import `FueterPolyaKO.Solution` for the proofs. Its dependency closure excludes Challenge and uses only `propext`, `Classical.choice` and `Quot.sound`. The admissibility definition in Challenge reproduces the [pinned definition](https://github.com/saasom/browkin-brzezinski-n4/blob/5d8cf0c211f3430ee250f956b36c933056b75299/BrowkinN4/Statement.lean).

Sigurd Høystad is the author and responsible maintainer. Under Sigurd Høystad’s direction, Gemini Neon and GPT 6.3 Astra contributed to mathematical exploration, Lean proof development, documentation and verification through ChatGPT and OpenAI Codex. [Apache-2.0 license](LICENSE).
