# pyright: strict
"""Intuitionistic first-order natural deduction with equality.

The term language is single-sorted and accepts caller-defined symbols. The
logical rules are independent of any arithmetic theory. Theory extensions
are trusted code and their use is tracked on every derived judgment.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass
from typing import NoReturn


class ProofError(ValueError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ProofError(message)


def _kind(value: object, kinds: tuple[type, ...]) -> bool:
    """Run-time check for values that static types claim, since Any can bypass them."""
    return type(value) in kinds


_sealing_open = True


class _Sealed:
    """Kernel classes cannot be subclassed once the module has been loaded.

    A subclass could inherit from two syntax classes at once, or replace the
    fields of Proof with properties, and pass isinstance-based checks.
    """

    __slots__ = ()

    def __init_subclass__(cls, **kwargs: object) -> None:
        require(_sealing_open, f"kernel class {cls.__name__} cannot be subclassed")
        super().__init_subclass__()

    def __reduce_ex__(self, protocol: object) -> NoReturn:
        # Unpickling restores fields without the constructor checks.
        raise ProofError("kernel objects cannot be pickled or copied")

    def __setstate__(self, state: object) -> NoReturn:
        raise ProofError("kernel objects cannot be restored from a state")


def _term_args(args: object) -> bool:
    """Arguments must be an immutable tuple of terms."""
    if type(args) is not tuple:
        return False
    items: tuple[object, ...] = args  # pyright: ignore[reportUnknownVariableType]
    return all(type(arg) in TERMS for arg in items)


@dataclass(frozen=True, eq=False, slots=True)
class Var(_Sealed):
    """Variables have identity; their names are for display only."""

    name: str


def var(name: str) -> Var:
    return Var(name)


@dataclass(frozen=True, eq=False, slots=True)
class Symbol(_Sealed):
    name: str
    arity: int

    def __post_init__(self) -> None:
        require(type(self.arity) is int and self.arity >= 0, "symbol arity must be a natural number")


@dataclass(frozen=True, slots=True)
class App(_Sealed):
    symbol: Symbol
    args: tuple[Term, ...]

    def __post_init__(self) -> None:
        require(_kind(self.symbol, (Symbol,)), "function symbol expected")
        require(len(self.args) == self.symbol.arity, "function arity mismatch")
        require(_term_args(self.args), "arguments must be a tuple of terms")


type Term = Var | App


def fv(term: Term) -> frozenset[Var]:
    match term:
        case Var():
            return frozenset({term})
        case App(_, args):
            return frozenset(name for arg in args for name in fv(arg))


def subst(term: Term, name: Var, value: Term) -> Term:
    match term:
        case Var():
            return value if term is name else term
        case App(symbol, args):
            return App(symbol, tuple(subst(arg, name, value) for arg in args))


@dataclass(frozen=True, slots=True)
class Atom(_Sealed):
    symbol: Symbol
    args: tuple[Term, ...]

    def __post_init__(self) -> None:
        require(_kind(self.symbol, (Symbol,)), "predicate symbol expected")
        require(len(self.args) == self.symbol.arity, "predicate arity mismatch")
        require(_term_args(self.args), "arguments must be a tuple of terms")


@dataclass(frozen=True, slots=True)
class And(_Sealed):
    left: Formula
    right: Formula

    def __post_init__(self) -> None:
        require(_kind(self.left, FORMULAS) and _kind(self.right, FORMULAS), "And operands")


@dataclass(frozen=True, slots=True)
class Eq(_Sealed):
    left: Term
    right: Term

    def __post_init__(self) -> None:
        require(_kind(self.left, TERMS) and _kind(self.right, TERMS), "Eq operands")


@dataclass(frozen=True, slots=True)
class Bottom(_Sealed):
    pass


@dataclass(frozen=True, slots=True)
class Imp(_Sealed):
    premise: Formula
    result: Formula

    def __post_init__(self) -> None:
        require(_kind(self.premise, FORMULAS) and _kind(self.result, FORMULAS), "Imp operands")


@dataclass(frozen=True, slots=True)
class Or(_Sealed):
    left: Formula
    right: Formula

    def __post_init__(self) -> None:
        require(_kind(self.left, FORMULAS) and _kind(self.right, FORMULAS), "Or operands")


@dataclass(frozen=True, slots=True)
class All(_Sealed):
    name: Var
    body: Formula

    def __post_init__(self) -> None:
        require(_kind(self.name, (Var,)) and _kind(self.body, FORMULAS), "All binder")


@dataclass(frozen=True, slots=True)
class Exists(_Sealed):
    name: Var
    body: Formula

    def __post_init__(self) -> None:
        require(_kind(self.name, (Var,)) and _kind(self.body, FORMULAS), "Exists binder")


type Formula = Atom | Eq | Bottom | Imp | And | Or | All | Exists
TERMS: tuple[type, ...] = (Var, App)
FORMULAS: tuple[type, ...] = (Atom, Eq, Bottom, Imp, And, Or, All, Exists)
FALSE = Bottom()


def free(formula: Formula) -> frozenset[Var]:
    match formula:
        case Atom(_, args):
            return frozenset(name for arg in args for name in fv(arg))
        case Eq(left, right):
            return fv(left) | fv(right)
        case Bottom():
            return frozenset()
        case Imp(left, right) | And(left, right) | Or(left, right):
            return free(left) | free(right)
        case All(name, body) | Exists(name, body):
            return free(body) - {name}


def substitute(formula: Formula, name: Var, value: Term) -> Formula:
    match formula:
        case Atom(symbol, args):
            return Atom(symbol, tuple(subst(arg, name, value) for arg in args))
        case Eq(left, right):
            return Eq(subst(left, name, value), subst(right, name, value))
        case Bottom():
            return formula
        case Imp(left, right):
            return Imp(substitute(left, name, value), substitute(right, name, value))
        case And(left, right):
            return And(substitute(left, name, value), substitute(right, name, value))
        case Or(left, right):
            return Or(substitute(left, name, value), substitute(right, name, value))
        case All(bound, body) | Exists(bound, body):
            if bound == name:
                return formula
            if bound in fv(value):
                fresh = var(bound.name)
                body = substitute(body, bound, fresh)
                bound = fresh
            body = substitute(body, name, value)
            return All(bound, body) if isinstance(formula, All) else Exists(bound, body)


def same(left: Formula, right: Formula) -> bool:
    """Proposition equality up to renaming bound variables."""
    if type(left) is not type(right):
        return False
    match left, right:
        case (All(a, p), All(b, q)) | (Exists(a, p), Exists(b, q)):
            fresh = var(a.name)
            return same(substitute(p, a, fresh), substitute(q, b, fresh))
        case (Imp(a, b), Imp(c, d)) | (And(a, b), And(c, d)) | (Or(a, b), Or(c, d)):
            return same(a, c) and same(b, d)
        case _:
            return left == right


@dataclass(frozen=True, eq=False, slots=True)
class Theory(_Sealed):
    """A named trust boundary for inference rules outside pure logic."""

    name: str


@dataclass(frozen=True, init=False, slots=True)
class TheoryRules(_Sealed):
    """Issue theory-dependent judgments from a private extension instance."""

    theory: Theory

    def __init__(self, name: str) -> None:
        object.__setattr__(self, "theory", Theory(name))

    def derive[P: Formula](
        self, conclusion: P, *premises: Proof[Formula],
        context: frozenset[Formula] | None = None,
    ) -> Proof[P]:
        """Issue a judgment after the theory module checks its own rule."""
        if context is None:
            context = frozenset(h for premise in premises for h in premise.context)
        return _issue(conclusion, context, *premises, theories=frozenset({self.theory}))


@dataclass(frozen=True, slots=True)
class Proof[P: Formula](_Sealed):
    conclusion: P
    context: frozenset[Formula]
    theories: frozenset[Theory]

    def __init__(
        self, conclusion: P, context: frozenset[Formula],
        theories: frozenset[Theory], key: object,
    ) -> None:
        require(key is _KEY, "proofs must be issued by kernel or theory rules")
        object.__setattr__(self, "conclusion", conclusion)
        object.__setattr__(self, "context", context)
        object.__setattr__(self, "theories", theories)


_KEY = object()


def _issue[P: Formula](
    p: P, context: frozenset[Formula], *parents: Proof[Formula],
    theories: frozenset[Theory] = frozenset(),
) -> Proof[P]:
    # Exact types: Python can still reach classes that look like kernel ones.
    require(type(p) in FORMULAS, "conclusion must be a kernel formula")
    require(all(type(parent) is Proof for parent in parents), "premises must be kernel proofs")
    inherited = frozenset(theory for parent in parents for theory in parent.theories)
    return Proof(p, context, inherited | theories, _KEY)


def assume[P: Formula](p: P) -> Proof[P]:
    return _issue(p, frozenset({p}))


def shape[P: Formula](proof: Proof[Formula], expected: type[P]) -> Proof[P]:
    p = proof.conclusion
    if not isinstance(p, expected):
        raise ProofError(f"expected {expected.__name__}, got {p!r}")
    return _issue(p, proof.context, proof)


def require_form(p: Formula, expected: type[Formula], rule: str) -> None:
    """Re-check a static formula type at run time; Any must not bypass it."""
    require(type(p) is expected, f"{rule} expects {expected.__name__}, got {type(p).__name__}")


def require_shape(proof: Proof[Formula], expected: type[Formula], rule: str) -> None:
    require_form(proof.conclusion, expected, rule)


_sealing_open = False
# dataclass(slots=True) adds __setstate__, which would set fields without
# the constructor checks. Fall back to the refusing method of _Sealed.
for _cls in _Sealed.__subclasses__():
    for _name in ("__getstate__", "__setstate__"):
        if _name in _cls.__dict__:
            delattr(_cls, _name)


def without(context: frozenset[Formula], assumption: Formula) -> frozenset[Formula]:
    return frozenset(p for p in context if not same(p, assumption))


def discharge(p: Formula, proof: Proof[Formula]) -> Proof[Imp]:
    return _issue(Imp(p, proof.conclusion), without(proof.context, p), proof)


def apply(fn: Proof[Imp], arg: Proof[Formula]) -> Proof[Formula]:
    require_shape(fn, Imp, "→E")
    require(same(fn.conclusion.premise, arg.conclusion), "→E premise mismatch")
    return _issue(fn.conclusion.result, fn.context | arg.context, fn, arg)


def gen(name: Var, proof: Proof[Formula]) -> Proof[All]:
    require(all(name not in free(h) for h in proof.context), "∀I variable escapes")
    return _issue(All(name, proof.conclusion), proof.context, proof)


def inst(proof: Proof[All], term: Term) -> Proof[Formula]:
    require_shape(proof, All, "∀E")
    return _issue(substitute(proof.conclusion.body, proof.conclusion.name, term),
                  proof.context, proof)


def specialize(proof: Proof[Formula], *terms: Term) -> Proof[Formula]:
    for term in terms:
        proof = inst(shape(proof, All), term)
    return proof


def absurd[P: Formula](p: P, proof: Proof[Bottom]) -> Proof[P]:
    require_shape(proof, Bottom, "⊥E")
    return _issue(p, proof.context, proof)


def left(proof: Proof[Formula], other: Formula) -> Proof[Or]:
    return _issue(Or(proof.conclusion, other), proof.context, proof)


def right(other: Formula, proof: Proof[Formula]) -> Proof[Or]:
    return _issue(Or(other, proof.conclusion), proof.context, proof)


def either[P: Formula](
    proof: Proof[Or],
    on_left: Callable[[Proof[Formula]], Proof[P]],
    on_right: Callable[[Proof[Formula]], Proof[P]],
) -> Proof[P]:
    require_shape(proof, Or, "∨E")
    p = proof.conclusion
    a, b = on_left(assume(p.left)), on_right(assume(p.right))
    require(same(a.conclusion, b.conclusion), "∨E branch conclusions differ")
    return _issue(a.conclusion, proof.context | without(a.context, p.left) |
                  without(b.context, p.right), proof, a, b)


def witness(p: Exists, term: Term, proof: Proof[Formula]) -> Proof[Exists]:
    require_form(p, Exists, "∃I")
    require(same(substitute(p.body, p.name, term), proof.conclusion), "∃I bad witness")
    return _issue(p, proof.context, proof)


def unpack[P: Formula](
    proof: Proof[Exists], branch: Callable[[Var, Proof[Formula]], Proof[P]],
) -> Proof[P]:
    require_shape(proof, Exists, "∃E")
    name = var(proof.conclusion.name.name)
    premise = substitute(proof.conclusion.body, proof.conclusion.name, name)
    result = branch(name, assume(premise))
    context = proof.context | without(result.context, premise)
    require(name not in free(result.conclusion) and all(name not in free(h) for h in context),
            "∃E witness escapes")
    return _issue(result.conclusion, context, proof, result)


def conjunction(a: Proof[Formula], b: Proof[Formula]) -> Proof[And]:
    return _issue(And(a.conclusion, b.conclusion), a.context | b.context, a, b)


def first(proof: Proof[And]) -> Proof[Formula]:
    require_shape(proof, And, "∧E")
    return _issue(proof.conclusion.left, proof.context, proof)


def second(proof: Proof[And]) -> Proof[Formula]:
    require_shape(proof, And, "∧E")
    return _issue(proof.conclusion.right, proof.context, proof)


def refl(term: Term) -> Proof[Eq]:
    return _issue(Eq(term, term), frozenset())


def substitute_equals(
    name: Var, body: Formula, equality: Proof[Eq], proof: Proof[Formula],
) -> Proof[Formula]:
    require_shape(equality, Eq, "=E")
    eq = equality.conclusion
    require(same(proof.conclusion, substitute(body, name, eq.left)),
            "equality substitution premise mismatch")
    return _issue(substitute(body, name, eq.right),
                  equality.context | proof.context, equality, proof)


def reverse(proof: Proof[Eq]) -> Proof[Eq]:
    require_shape(proof, Eq, "=E")
    a = proof.conclusion.left
    name = var("x")
    return shape(substitute_equals(name, Eq(name, a), proof, refl(a)), Eq)


def closed(
    p: Formula, proof: Proof[Formula], *, allowed_theories: Iterable[Theory] = (),
) -> None:
    require(type(proof) is Proof and type(p) in FORMULAS, "closed expects a kernel proof")
    unexpected = proof.theories.difference(allowed_theories)
    require(not unexpected, f"unapproved theories: {sorted(t.name for t in unexpected)!r}")
    require(not proof.context, f"open hypotheses: {proof.context!r}")
    require(not free(p) and same(p, proof.conclusion), f"unexpected theorem: {proof.conclusion!r}")


def forall(proof: Proof[Formula], *names: Var) -> Proof[Formula]:
    for name in reversed(names):
        proof = gen(name, proof)
    return proof


def quantified(p: Formula, *names: Var) -> Formula:
    for name in reversed(names):
        p = All(name, p)
    return p


def eq_at(proof: Proof[Formula], *terms: Term) -> Proof[Eq]:
    return shape(specialize(proof, *terms), Eq)
