# pyright: strict
"""Proof that the quotient of natural-number pairs is an ordered domain.

Run with Python 3.12+. See peano_ordered_domain.md for the trust boundary.
"""

from __future__ import annotations

from dataclasses import dataclass

from fol_kernel import (
    FALSE, All, Bottom, Eq, Exists, Formula, Imp, Or, Proof, ProofError,
    Term, Var, absurd, assume, discharge, either, forall, left, quantified,
    require, reverse, right, same, shape, specialize, substitute, unpack, var,
    witness,
)
from peano_arithmetic import (
    O, Z, Naturals, add, closed_peano, distinct, gap, mul, natural_comparison, succ,
)


@dataclass(frozen=True)
class Pair:
    positive: Term
    negative: Term


def nz(a: Term) -> Pair:
    return Pair(a, Z)


ZERO, ONE = nz(Z), nz(O)


def ze(x: Pair, y: Pair) -> Eq:
    return Eq(add(x.positive, y.negative), add(y.positive, x.negative))


def za(x: Pair, y: Pair) -> Pair:
    return Pair(add(x.positive, y.positive), add(x.negative, y.negative))


def zn(x: Pair) -> Pair:
    return Pair(x.negative, x.positive)


def zm(x: Pair, y: Pair) -> Pair:
    a, b, c, d = x.positive, x.negative, y.positive, y.negative
    return Pair(add(mul(a, c), mul(b, d)), add(mul(a, d), mul(b, c)))


def lt(x: Pair, y: Pair) -> Exists:
    return gap(add(x.positive, y.negative), add(y.positive, x.negative))


def order_cases(x: Pair, y: Pair) -> Or:
    return Or(ze(x, y), Or(lt(x, y), lt(y, x)))


def signed(x: Pair, *, positive: bool) -> Exists:
    k = var("k")
    target = nz(succ(k))
    return Exists(k, ze(x, target if positive else zn(target)))


@dataclass(frozen=True)
class Integers:
    nat: Naturals
    compare: Proof[All]

    def eq(self, x: Pair, y: Pair, *h: tuple[int, Term, Proof[Eq]]) -> Proof[Eq]:
        p = ze(x, y)
        return self.nat.balance(p.left, p.right, *h)

    def lift(self, p: Or, x: Pair, y: Pair) -> Proof[Or]:
        h = specialize(self.compare, add(x.positive, y.negative), add(y.positive, x.negative))
        require(same(h.conclusion, p), "integer comparison does not match natural comparison")
        return shape(h, Or)

    def lt_witness(
        self, x: Pair, y: Pair, k: Term, *h: tuple[int, Term, Proof[Eq]],
    ) -> Proof[Exists]:
        p = lt(x, y)
        goal = substitute(p.body, p.name, k)
        if not isinstance(goal, Eq):
            raise ProofError("strict order must have an equational body")
        return witness(p, k, self.nat.balance(goal.left, goal.right, *h))

    def lt_transport(
        self, x2: Pair, y2: Pair, xy: Proof[Exists], hx: Proof[Eq], hy: Proof[Eq],
    ) -> Proof[Exists]:
        return unpack(xy, lambda k, h: self.lt_witness(
            x2, y2, k, (1, O, shape(h, Eq)), (1, O, hx), (-1, O, hy)))

    def lt_trans(self, x: Pair, z: Pair, xy: Proof[Exists], yz: Proof[Exists]) -> Proof[Exists]:
        def first(k: Var, h: Proof[Formula]) -> Proof[Exists]:
            return unpack(yz, lambda j, q: self.lt_witness(
                x, z, add(k, succ(j)), (1, O, shape(h, Eq)), (1, O, shape(q, Eq))))
        return unpack(xy, first)

    def lt_asym(self, x: Pair, xy: Proof[Exists], yx: Proof[Exists]) -> Proof[Bottom]:
        return self.lt_irrefl(self.lt_trans(x, x, xy, yx))

    def lt_irrefl(self, xx: Proof[Exists]) -> Proof[Bottom]:
        return unpack(xx, lambda k, h: distinct(self.nat.balance(Z, succ(k), (1, O, shape(h, Eq)))))

    def mul_cong(
        self, x: Pair, x2: Pair, y: Pair, y2: Pair, hx: Proof[Eq], hy: Proof[Eq],
    ) -> Proof[Eq]:
        return self.eq(zm(x, y), zm(x2, y2),
                       (1, y.positive, hx), (-1, y.negative, hx),
                       (1, x2.positive, hy), (-1, x2.negative, hy))

    def add_order(
        self, x: Pair, y: Pair, t: Pair, xy: Proof[Exists],
    ) -> Proof[Exists]:
        return unpack(xy, lambda k, h: self.lt_witness(
            za(x, t), za(y, t), k, (1, O, shape(h, Eq))))

    def signs(self, x: Pair) -> Proof[Or]:
        positive, negative = signed(x, positive=True), signed(x, positive=False)

        def zero(h: Proof[Formula]) -> Proof[Or]:
            return left(h, Or(positive, negative))

        def nonzero(h: Proof[Formula]) -> Proof[Or]:
            def neg(k: Var, q: Proof[Formula]) -> Proof[Or]:
                p = witness(negative, k, self.eq(x, zn(nz(succ(k))), (-1, O, shape(q, Eq))))
                return right(ze(x, ZERO), right(positive, p))

            def pos(k: Var, q: Proof[Formula]) -> Proof[Or]:
                p = witness(positive, k, self.eq(x, nz(succ(k)), (1, O, shape(q, Eq))))
                return right(ze(x, ZERO), left(p, negative))

            return either(shape(h, Or), lambda q: unpack(shape(q, Exists), neg),
                          lambda q: unpack(shape(q, Exists), pos))

        return either(self.lift(order_cases(x, ZERO), x, ZERO), zero, nonzero)

    def mul_positive(self, x: Pair, y: Pair, px: Proof[Exists], py: Proof[Exists]) -> Proof[Exists]:
        def first(k: Var, h: Proof[Formula]) -> Proof[Exists]:
            def second(j: Var, q: Proof[Formula]) -> Proof[Exists]:
                a, b = nz(succ(k)), nz(succ(j))
                hx = self.eq(a, x, (-1, O, shape(h, Eq)))
                hy = self.eq(b, y, (-1, O, shape(q, Eq)))
                # S(k) * S(j) reduces to S(j + k*S(j)).
                pred = add(j, mul(k, succ(j)))
                p = self.lt_witness(ZERO, zm(a, b), pred)
                return self.lt_transport(ZERO, zm(x, y), p, self.eq(ZERO, ZERO),
                                         self.mul_cong(a, x, b, y, hx, hy))
            return unpack(py, second)
        return unpack(px, first)

    def zero_product(self, x: Pair, y: Pair, xy: Proof[Eq]) -> Proof[Or]:
        goal = Or(ze(x, ZERO), ze(y, ZERO))

        def nonzero(x_signs: Proof[Formula]) -> Proof[Or]:
            def with_x(i: Var, hx: Proof[Formula], x_positive: bool) -> Proof[Or]:
                a = nz(succ(i)) if x_positive else zn(nz(succ(i)))

                def y_nonzero(y_signs: Proof[Formula]) -> Proof[Or]:
                    def with_y(j: Var, hy: Proof[Formula], y_positive: bool) -> Proof[Or]:
                        b = nz(succ(j)) if y_positive else zn(nz(succ(j)))
                        prod = self.mul_cong(x, a, y, b, shape(hx, Eq), shape(hy, Eq))
                        q = mul(succ(i), succ(j))
                        sign = 1 if x_positive == y_positive else -1
                        impossible = self.nat.balance(q, Z, (sign, O, xy), (-sign, O, prod))
                        return absurd(goal, distinct(impossible))

                    return either(shape(y_signs, Or),
                                  lambda p: unpack(shape(p, Exists), lambda j, h: with_y(j, h, True)),
                                  lambda p: unpack(shape(p, Exists), lambda j, h: with_y(j, h, False)))

                return either(self.signs(y), lambda h: right(goal.left, h), y_nonzero)

            return either(shape(x_signs, Or),
                          lambda p: unpack(shape(p, Exists), lambda i, h: with_x(i, h, True)),
                          lambda p: unpack(shape(p, Exists), lambda i, h: with_x(i, h, False)))

        return either(self.signs(x), lambda h: left(h, goal.right), nonzero)


def prove_ordered_domain() -> dict[str, Proof[Formula]]:
    nat = Naturals.prove()
    integers = Integers(nat, natural_comparison())
    theorems: dict[str, Proof[Formula]] = {}

    def pair(name: str) -> tuple[Pair, tuple[Var, Var]]:
        parts = var(name + "₊"), var(name + "₋")
        return Pair(*parts), parts

    x, xs = pair("x")
    y, ys = pair("y")
    z, zs = pair("z")
    x2, x2s = pair("u")
    y2, y2s = pair("v")
    a, b = var("a"), var("b")
    xy, yz = ze(x, y), ze(y, z)
    xx2, yy2 = ze(x, x2), ze(y, y2)
    lxy, lyz, lyx = lt(x, y), lt(y, z), lt(y, x)
    px, py = lt(ZERO, x), lt(ZERO, y)
    product_zero = ze(zm(x, y), ZERO)

    def record(
        label: str, names: tuple[Var, ...], target: Formula, proof: Proof[Formula],
        *hypotheses: Formula,
    ) -> None:
        for hypothesis in reversed(hypotheses):
            target = Imp(hypothesis, target)
            proof = discharge(hypothesis, proof)
        theorem = forall(proof, *names)
        closed_peano(quantified(target, *names), theorem)
        theorems[label] = theorem

    def equality(
        label: str, names: tuple[Var, ...], a: Pair, b: Pair,
        *certificate: tuple[int, Term, Eq],
    ) -> None:
        record(label, names, ze(a, b),
               integers.eq(a, b, *((s, f, assume(h)) for s, f, h in certificate)),
               *(h for _, _, h in certificate))

    # Equivalence relation on representatives.
    equality("equivalence.refl", xs, x, x)
    equality("equivalence.symm", xs + ys, y, x, (-1, O, xy))
    equality("equivalence.trans", xs + ys + zs, x, z, (1, O, xy), (1, O, yz))

    # Pair operations descend to the quotient.
    equality("congruence.add", xs + x2s + ys + y2s, za(x, y), za(x2, y2),
             (1, O, xx2), (1, O, yy2))
    equality("congruence.neg", xs + x2s, zn(x), zn(x2), (-1, O, xx2))
    record("congruence.mul", xs + x2s + ys + y2s, ze(zm(x, y), zm(x2, y2)),
           integers.mul_cong(x, x2, y, y2, assume(xx2), assume(yy2)), xx2, yy2)
    record("congruence.lt", xs + x2s + ys + y2s, lt(x2, y2),
           integers.lt_transport(x2, y2, assume(lxy), assume(xx2), assume(yy2)), xx2, yy2, lxy)
    record("congruence.lt.reverse", xs + x2s + ys + y2s, lxy,
           integers.lt_transport(x, y, assume(lt(x2, y2)),
                                 reverse(assume(xx2)), reverse(assume(yy2))),
           xx2, yy2, lt(x2, y2))

    # Commutative unital ring laws.
    equality("ring.add_assoc", xs + ys + zs, za(za(x, y), z), za(x, za(y, z)))
    equality("ring.add_comm", xs + ys, za(x, y), za(y, x))
    equality("ring.add_zero", xs, za(x, ZERO), x)
    equality("ring.add_inverse", xs, za(x, zn(x)), ZERO)
    equality("ring.mul_assoc", xs + ys + zs, zm(zm(x, y), z), zm(x, zm(y, z)))
    equality("ring.mul_comm", xs + ys, zm(x, y), zm(y, x))
    equality("ring.mul_one", xs, zm(x, ONE), x)
    equality("ring.mul_zero", xs, zm(x, ZERO), ZERO)
    equality("ring.distrib", xs + ys + zs, zm(x, za(y, z)), za(zm(x, y), zm(x, z)))
    record("ring.one_nonzero", (), Imp(ze(ONE, ZERO), FALSE),
           discharge(ze(ONE, ZERO), distinct(assume(ze(ONE, ZERO)))))
    record("domain.zero_product", xs + ys, Or(ze(x, ZERO), ze(y, ZERO)),
           integers.zero_product(x, y, assume(product_zero)), product_zero)

    # Strict total order and compatibility with ring operations.
    record("order.irrefl", xs, FALSE, integers.lt_irrefl(assume(lt(x, x))), lt(x, x))
    record("order.trans", xs + ys + zs, lt(x, z),
           integers.lt_trans(x, z, assume(lxy), assume(lyz)), lxy, lyz)
    record("order.total", xs + ys, order_cases(x, y),
           integers.lift(order_cases(x, y), x, y))
    record("order.asymm", xs + ys, FALSE, integers.lt_asym(x, assume(lxy), assume(lyx)),
           lxy, lyx)
    same_endpoints = integers.lt_transport(x, x, assume(lxy), integers.eq(x, x), reverse(assume(xy)))
    record("order.lt_ne", xs + ys, FALSE, integers.lt_irrefl(same_endpoints), lxy, xy)
    record("order.add", xs + ys + zs, lt(za(x, z), za(y, z)),
           integers.add_order(x, y, z, assume(lxy)), lxy)
    record("order.mul_positive", xs + ys, lt(ZERO, zm(x, y)),
           integers.mul_positive(x, y, assume(px), assume(py)), px, py)
    record("order.zero_lt_one", (), lt(ZERO, ONE), integers.lt_witness(ZERO, ONE, Z))
    record("order.signs", xs, Or(ze(x, ZERO), Or(signed(x, positive=True),
                                                signed(x, positive=False))), integers.signs(x))

    # The natural embedding into the quotient preserves and reflects order.
    equality("embedding.zero", (), nz(Z), ZERO)
    equality("embedding.one", (), nz(O), ONE)
    equality("embedding.add", (a, b), nz(add(a, b)), za(nz(a), nz(b)))
    equality("embedding.mul", (a, b), nz(mul(a, b)), zm(nz(a), nz(b)))
    record("embedding.injective", (a, b), Eq(a, b),
           nat.balance(a, b, (1, O, assume(ze(nz(a), nz(b))))), ze(nz(a), nz(b)))

    def reflect(k: Var, h: Proof[Formula]) -> Proof[Exists]:
        return witness(gap(a, b), k,
                       nat.balance(b, add(a, succ(k)), (1, O, shape(h, Eq))))

    rec_nat, rec_int = gap(a, b), lt(nz(a), nz(b))
    record("embedding.lt", (a, b), rec_int,
           unpack(assume(rec_nat), lambda k, h: integers.lt_witness(
               nz(a), nz(b), k, (1, O, shape(h, Eq)))), rec_nat)
    record("embedding.lt.reverse", (a, b), rec_nat, unpack(assume(rec_int), reflect), rec_int)
    return theorems


if __name__ == "__main__":
    proved = prove_ordered_domain()
    for label in proved:
        print(f"OK {label}")
    print(f"{len(proved)} closed theorems")
