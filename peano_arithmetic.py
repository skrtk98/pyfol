# pyright: strict
"""Peano arithmetic over the single-sorted first-order proof kernel."""

from __future__ import annotations

from collections import Counter
from collections.abc import Callable
from dataclasses import dataclass

from fol_kernel import (
    FALSE, All, App, Bottom, Eq, Exists, Formula, Imp, Or, Proof, ProofError,
    Symbol, Term, TheoryRules, Var, apply, assume, closed, discharge, either,
    eq_at, forall, free, gen, inst, left, quantified, require, require_shape, reverse, right,
    same, shape, specialize, substitute, unpack, var, without, witness,
)

_RULES = TheoryRules("Peano arithmetic")
PEANO = _RULES.theory


class Symbols:
    ZERO = Symbol("0", 0)
    SUCC = Symbol("S", 1)
    ADD = Symbol("+", 2)
    MUL = Symbol("*", 2)


Z = App(Symbols.ZERO, ())


def succ(pred: Term) -> App:
    return App(Symbols.SUCC, (pred,))


def add(left: Term, right: Term) -> App:
    return App(Symbols.ADD, (left, right))


def mul(left: Term, right: Term) -> App:
    return App(Symbols.MUL, (left, right))


O = succ(Z)


def induct(
    name: Var, body: Formula, base: Proof[Formula],
    step: Callable[[Proof[Formula]], Proof[Formula]],
) -> Proof[All]:
    require(same(base.conclusion, substitute(body, name, Z)), "induction base")
    successor = step(assume(body))
    require(same(successor.conclusion, substitute(body, name, succ(name))),
            f"induction step mismatch: {successor.conclusion!r}")
    context = base.context | without(successor.context, body)
    require(all(name not in free(h) for h in context), "induction variable escapes")
    return _RULES.derive(All(name, body), base, successor, context=context)


def reduce(term: Term) -> Term:
    """Computational equations for the left-recursive + and *."""
    match term:
        case App(Symbols.SUCC, (pred,)):
            return succ(reduce(pred))
        case App(Symbols.ADD, (left, right)):
            left, right = reduce(left), reduce(right)
            match left:
                case App(Symbols.ZERO, ()):
                    return right
                case App(Symbols.SUCC, (pred,)):
                    return succ(reduce(add(pred, right)))
                case _:
                    return add(left, right)
        case App(Symbols.MUL, (left, right)):
            left, right = reduce(left), reduce(right)
            match left:
                case App(Symbols.ZERO, ()):
                    return Z
                case App(Symbols.SUCC, (pred,)):
                    return reduce(add(right, mul(pred, right)))
                case _:
                    return mul(left, right)
        case _:
            return term


def rewrite(term: Term, left: Term, right: Term) -> Term:
    if term == left:
        return right
    match term:
        case App(symbol, args):
            return App(symbol, tuple(rewrite(arg, left, right) for arg in args))
        case Var():
            return term


def conv(left: Term, right: Term, *rules: Proof[Eq]) -> Proof[Eq]:
    return _conversion(left, right, rules)


def _conversion(
    left: Term, right: Term, rules: tuple[Proof[Eq], ...], *, additive_laws: tuple[Proof[All], ...] = (),
) -> Proof[Eq]:
    a, b = reduce(left), reduce(right)
    for rule in rules:
        require_shape(rule, Eq, "conversion")
        old, new = reduce(rule.conclusion.left), reduce(rule.conclusion.right)
        a, b = reduce(rewrite(a, old, new)), reduce(rewrite(b, old, new))
    equal = poly(a, products=False) == poly(b, products=False) if additive_laws else a == b
    require(equal, f"conversion failed: {a!r} vs {b!r}")
    return _RULES.derive(Eq(left, right), *rules, *additive_laws)


def inject(proof: Proof[Eq]) -> Proof[Eq]:
    require_shape(proof, Eq, "successor injectivity")
    a, b = reduce(proof.conclusion.left), reduce(proof.conclusion.right)
    match a, b:
        case App(Symbols.SUCC, (m,)), App(Symbols.SUCC, (n,)):
            return _RULES.derive(Eq(m, n), proof)
        case _:
            raise ProofError("successor injectivity requires S(a) = S(b)")


def distinct(proof: Proof[Eq]) -> Proof[Bottom]:
    require_shape(proof, Eq, "zero/successor disjointness")
    a, b = reduce(proof.conclusion.left), reduce(proof.conclusion.right)
    match a, b:
        case (App(Symbols.ZERO, ()), App(Symbols.SUCC, (_,))) | (
            App(Symbols.SUCC, (_,)), App(Symbols.ZERO, ())
        ):
            return _RULES.derive(FALSE, proof)
        case _:
            raise ProofError("disjointness requires 0 = S(a) or S(a) = 0")


def closed_peano(p: Formula, proof: Proof[Formula]) -> None:
    closed(p, proof, allowed_theories=(PEANO,))


type Monomial = frozenset[tuple[Term, int]]
type Polynomial = dict[Monomial, int]


def sum_poly(a: Polynomial, b: Polynomial, scale: int = 1) -> Polynomial:
    result = a.copy()
    for monomial, coefficient in b.items():
        total = result.get(monomial, 0) + scale * coefficient
        if total:
            result[monomial] = total
        else:
            result.pop(monomial, None)
    return result


def product_poly(a: Polynomial, b: Polynomial) -> Polynomial:
    result: Polynomial = {}
    for m, c in a.items():
        for n, d in b.items():
            powers: Counter[Term] = Counter(dict(m))
            powers.update(dict(n))
            key = frozenset(powers.items())
            result[key] = result.get(key, 0) + c * d
    return {m: c for m, c in result.items() if c}


def poly(term: Term, *, products: bool = True) -> Polynomial:
    match term:
        case App(Symbols.ZERO, ()):
            return {}
        case App(Symbols.SUCC, (pred,)):
            return sum_poly(poly(pred, products=products), {frozenset(): 1})
        case App(Symbols.ADD, (left, right)):
            return sum_poly(poly(left, products=products), poly(right, products=products))
        case App(Symbols.MUL, (left, right)) if products:
            return product_poly(poly(left), poly(right))
        case _:
            return {frozenset({(term, 1)}): 1}


@dataclass(frozen=True)
class Naturals:
    add_zero: Proof[All]
    add_succ: Proof[All]
    add_assoc: Proof[All]
    add_comm: Proof[All]
    mul_zero: Proof[All]
    mul_one: Proof[All]
    mul_comm: Proof[All]
    mul_assoc: Proof[All]
    distrib: Proof[All]
    cancel: Proof[All]

    @staticmethod
    def prove() -> Naturals:
        a, b, c = var("a"), var("b"), var("c")
        az = induct(a, Eq(add(a, Z), a), conv(add(Z, Z), Z),
                    lambda ih: conv(add(succ(a), Z), succ(a), shape(ih, Eq)))
        as_ = induct(
            a, All(b, Eq(add(a, succ(b)), succ(add(a, b)))),
            gen(b, conv(add(Z, succ(b)), succ(add(Z, b)))),
            lambda ih: gen(b, conv(add(succ(a), succ(b)), succ(add(succ(a), b)),
                                   eq_at(ih, b))),
        )
        aa = induct(
            a, quantified(Eq(add(add(a, b), c), add(a, add(b, c))), b, c),
            forall(conv(add(add(Z, b), c), add(Z, add(b, c))), b, c),
            lambda ih: forall(conv(add(add(succ(a), b), c), add(succ(a), add(b, c)),
                                   eq_at(ih, b, c)), b, c),
        )
        ac = induct(
            a, All(b, Eq(add(a, b), add(b, a))),
            gen(b, conv(add(Z, b), add(b, Z), eq_at(az, b))),
            lambda ih: gen(b, conv(add(succ(a), b), add(b, succ(a)),
                                   eq_at(as_, b, a), eq_at(ih, b))),
        )
        closed_peano(All(a, Eq(add(a, Z), a)), az)
        closed_peano(quantified(Eq(add(a, succ(b)), succ(add(a, b))), a, b), as_)
        closed_peano(quantified(Eq(add(add(a, b), c), add(a, add(b, c))), a, b, c), aa)
        closed_peano(quantified(Eq(add(a, b), add(b, a)), a, b), ac)

        # The preceding checked laws justify collecting sums. Products are
        # opaque atoms at this stage, so multiplicative laws cannot be used.
        def linear(left: Term, right: Term, *rules: Proof[Eq]) -> Proof[Eq]:
            return _conversion(left, right, rules, additive_laws=(az, as_, aa, ac))

        mz = induct(a, Eq(mul(a, Z), Z), conv(mul(Z, Z), Z),
                    lambda ih: conv(mul(succ(a), Z), Z, shape(ih, Eq)))
        ms = induct(
            a, All(b, Eq(mul(a, succ(b)), add(a, mul(a, b)))),
            gen(b, conv(mul(Z, succ(b)), add(Z, mul(Z, b)))),
            lambda ih: gen(b, linear(mul(succ(a), succ(b)), add(succ(a), mul(succ(a), b)),
                                     eq_at(ih, b))),
        )
        mc = induct(
            a, All(b, Eq(mul(a, b), mul(b, a))),
            gen(b, conv(mul(Z, b), mul(b, Z), eq_at(mz, b))),
            lambda ih: gen(b, conv(mul(succ(a), b), mul(b, succ(a)),
                                   eq_at(ms, b, a), eq_at(ih, b))),
        )
        mo = gen(a, conv(mul(a, O), a, eq_at(mc, a, O), eq_at(az, a)))
        md = induct(
            a, quantified(Eq(mul(add(a, b), c), add(mul(a, c), mul(b, c))), b, c),
            forall(conv(mul(add(Z, b), c), add(mul(Z, c), mul(b, c))), b, c),
            lambda ih: forall(linear(mul(add(succ(a), b), c),
                                     add(mul(succ(a), c), mul(b, c)),
                                     eq_at(ih, b, c)), b, c),
        )
        ma = induct(
            a, quantified(Eq(mul(mul(a, b), c), mul(a, mul(b, c))), b, c),
            forall(conv(mul(mul(Z, b), c), mul(Z, mul(b, c))), b, c),
            lambda ih: forall(conv(mul(mul(succ(a), b), c), mul(succ(a), mul(b, c)),
                                   eq_at(md, b, mul(a, b), c), eq_at(ih, b, c)), b, c),
        )

        goal = Eq(b, c)
        zero_hyp = Eq(add(Z, b), add(Z, c))
        step_hyp = Eq(add(succ(a), b), add(succ(a), c))
        cancel_body = quantified(Imp(Eq(add(a, b), add(a, c)), goal), b, c)

        def cancel_step(ih: Proof[Formula]) -> Proof[Formula]:
            reduced = inject(assume(step_hyp))
            result = apply(shape(specialize(ih, b, c), Imp), reduced)
            return forall(discharge(step_hyp, result), b, c)

        cancel = induct(a, cancel_body,
                        forall(discharge(zero_hyp, conv(b, c, assume(zero_hyp))), b, c),
                        cancel_step)

        closed_peano(All(a, Eq(mul(a, Z), Z)), mz)
        closed_peano(All(a, Eq(mul(a, O), a)), mo)
        closed_peano(quantified(Eq(mul(a, b), mul(b, a)), a, b), mc)
        closed_peano(quantified(Eq(mul(mul(a, b), c), mul(a, mul(b, c))), a, b, c), ma)
        closed_peano(quantified(Eq(mul(add(a, b), c), add(mul(a, c), mul(b, c))), a, b, c), md)
        closed_peano(All(a, cancel_body), cancel)
        return Naturals(az, as_, aa, ac, mz, mo, mc, ma, md, cancel)

    def balance(
        self, a: Term, b: Term, *certificate: tuple[int, Term, Proof[Eq]],
    ) -> Proof[Eq]:
        """Check a-b = Σ sign·factor·(lhs-rhs) in the meta-level Z[X]."""
        # This rule uses the checked semiring laws and additive cancellation.
        # See the accompanying notes for the positive/negative decomposition.
        difference = sum_poly(poly(a), poly(b), -1)
        known: Polynomial = {}
        premises: list[Proof[Formula]] = []
        for entry in certificate:
            # Read each entry exactly once, from an exact tuple: a tuple subclass
            # could yield one proof to the check and another to the issued proof.
            require(type(entry) is tuple and len(entry) == 3,
                    "certificate entries must be (sign, factor, proof) tuples")
            sign, factor, proof = entry
            # Exact integer arithmetic only: float coefficients round silently.
            require(type(sign) is int, "certificate coefficients must be int")
            require(_is_term(factor), "certificate factor must be a term")
            require_shape(proof, Eq, "polynomial certificate")
            eq = proof.conclusion
            delta = sum_poly(poly(eq.left), poly(eq.right), -1)
            known = sum_poly(known, product_poly(poly(factor), delta), sign)
            premises.append(proof)
        require(difference == known, f"polynomial certificate failed: {a!r} vs {b!r}")
        return _RULES.derive(
            Eq(a, b), self.add_zero, self.add_succ, self.add_assoc, self.add_comm,
            self.mul_zero, self.mul_one, self.mul_comm, self.mul_assoc, self.distrib,
            self.cancel, *premises,
        )


def _is_term(value: object) -> bool:
    return type(value) in (Var, App)


def gap(a: Term, b: Term) -> Exists:
    """The strict natural order a < b."""
    k = var("k")
    return Exists(k, Eq(b, add(a, succ(k))))


def compare(a: Term, b: Term) -> Or:
    return Or(Eq(a, b), Or(gap(a, b), gap(b, a)))


def natural_comparison() -> Proof[All]:
    a, b, pred = var("a"), var("b"), var("pred")
    # Every n is zero or a successor, by induction on n.
    split = induct(
        b, Or(Eq(b, Z), Exists(pred, Eq(b, succ(pred)))),
        left(conv(Z, Z), Exists(pred, Eq(Z, succ(pred)))),
        lambda _: right(Eq(succ(b), Z),
                        witness(Exists(pred, Eq(succ(b), succ(pred))), b,
                                conv(succ(b), succ(b)))),
    )

    def base() -> Proof[All]:
        def nonzero(proof: Proof[Formula]) -> Proof[Or]:
            def step(k: Var, eq: Proof[Formula]) -> Proof[Or]:
                p = witness(gap(Z, b), k, conv(b, add(Z, succ(k)), shape(eq, Eq)))
                return right(Eq(Z, b), left(p, gap(b, Z)))
            return unpack(shape(proof, Exists), step)

        return gen(b, either(shape(inst(split, b), Or),
                             lambda eq: left(reverse(shape(eq, Eq)), Or(gap(Z, b), gap(b, Z))),
                             nonzero))

    def step(ih: Proof[Formula]) -> Proof[All]:
        sa = succ(a)

        def b_zero(proof: Proof[Formula]) -> Proof[Or]:
            w = witness(gap(b, sa), a, conv(sa, add(b, sa), shape(proof, Eq)))
            return right(Eq(sa, b), right(gap(sa, b), w))

        def b_successor(proof: Proof[Formula]) -> Proof[Or]:
            def use_pred(k: Var, eq: Proof[Formula]) -> Proof[Or]:
                e = shape(eq, Eq)

                def equal(p: Proof[Formula]) -> Proof[Or]:
                    return left(conv(sa, b, e, shape(p, Eq)), Or(gap(sa, b), gap(b, sa)))

                def unequal(p: Proof[Formula]) -> Proof[Or]:
                    def up(h: Var, q: Proof[Formula]) -> Proof[Or]:
                        w = witness(gap(sa, b), h, conv(b, add(sa, succ(h)), e, shape(q, Eq)))
                        return right(Eq(sa, b), left(w, gap(b, sa)))

                    def down(h: Var, q: Proof[Formula]) -> Proof[Or]:
                        w = witness(gap(b, sa), h, conv(sa, add(b, succ(h)), e, shape(q, Eq)))
                        return right(Eq(sa, b), right(gap(sa, b), w))

                    return either(shape(p, Or), lambda q: unpack(shape(q, Exists), up),
                                  lambda q: unpack(shape(q, Exists), down))

                return either(shape(specialize(ih, k), Or), equal, unequal)
            return unpack(shape(proof, Exists), use_pred)

        return gen(b, either(shape(inst(split, b), Or), b_zero, b_successor))

    theorem = induct(a, All(b, compare(a, b)), base(), step)
    closed_peano(quantified(compare(a, b), a, b), theorem)
    return theorem
