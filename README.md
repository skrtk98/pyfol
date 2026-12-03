# Peano 自然数から整数の順序整域へ

自然数の演算を再帰で定義し、自然数のペアの商に入る等号・演算・順序の法則を検証する。変数を記号のまま扱い、基底部と記号的な帰納段階から普遍量化された等式を得る。

| ファイル | 責務 |
| --- | --- |
| [fol_kernel.py](fol_kernel.py) | 単一ソートの直観主義一階論理と等号。関数記号・述語記号、証明、代入、自然演繹の規則を定義する。 |
| [peano_arithmetic.py](peano_arithmetic.py) | ゼロ・後者・加法・乗法の記号、算術固有の規則、半環の法則、消去律、自然数の大小比較を定義する。 |
| [peano_ordered_domain.py](peano_ordered_domain.py) | 自然数のペアから整数の演算・順序を定義し、順序整域の法則を組み立てる。 |

## 解説記事（Qiita）

1. [Pythonで一階論理の証明カーネルを作る：証明は推論規則からしか作れない](https://qiita.com/skrtk98/items/41a8992fa0c177b5df52)
2. [Pythonの証明カーネルにペアノ算術を載せる：帰納法・計算規則・多項式の証明書](https://qiita.com/skrtk98/items/ef418ba8c1848f7d8cbe)
3. [自然数のペアから整数の順序整域へ：35の定理をPythonの証明カーネルで検証する](https://qiita.com/skrtk98/items/7c46937f86e4aa502cad)

## 実行

3つの Python ファイルを同じディレクトリに置く。証明器の実行には Python 3.12 以降の標準ライブラリを使う。型検査には Node.js と npm を使う。

```sh
python peano_ordered_domain.py
npm exec --yes --package=pyright@1.1.414 -- pyright --pythonversion 3.12 fol_kernel.py peano_arithmetic.py peano_ordered_domain.py
```

各 Python ファイルの `# pyright: strict` が厳格モードを有効にする。実行すると整数段階の閉じた定理と自然数の埋め込みについて計 35 件を表示する。その前段で自然数の算術補題と大小比較も検証する。各定理の式と仮定集合は `prove_ordered_domain()` の戻り値から参照できる。

## 1. Curry–Howard 対応を Python に写す

`Proof[P]` は、命題の構文の種類 `P` と仮定集合を持つ。型と推論規則の対応は次のとおり。

| 論理 | Python の証明コード |
| --- | --- |
| 仮定 $A$ | `assume(A)` が $A\vdash A$ を作る |
| $A\to B$ | `discharge(A, proof_of_b)` で $A$ を閉じ、`apply(f, a)` で適用する |
| $A\land B$ | `conjunction` で導入し、`first` / `second` で各成分を得る |
| $A\lor B$ | `left` / `right` で導入し、`either` に二つの証明関数を渡して除去する |
| $\forall n\,P(n)$ | `gen` で変数を束縛し、`inst` で項を代入する |
| $\exists n\,P(n)$ | `witness` に証人 $t$ と $P(t)$ の証明を渡す。 `unpack` は新鮮な記号と仮定を枝に渡す |
| $\bot$ | `absurd` に矛盾の証明を渡し、目的の命題を導く |
| 自然数の帰納法（ペアノ算術） | `induct` に $P(0)$ の証明と $P(n)\vdash P(S(n))$ を作る関数を渡す |

たとえば次のコードでは、Pyright が `fn` を `Proof[Imp]` として検査する。関数内部では証明器が、引数の結論が実際に含意の前件と一致するかを調べる。

```python
def apply(fn: Proof[Imp], arg: Proof[Formula]) -> Proof[Formula]:
    require(same(fn.conclusion.premise, arg.conclusion), "→E premise mismatch")
    return _issue(fn.conclusion.result, fn.context | arg.context, fn, arg)
```

`Proof[Eq]` という型からは、左辺・右辺の具体的な項までは決まらない。たとえば $a=b$ と $a=c$ の証明はいずれも `Proof[Eq]` になる。Pyright は型で区別できる推論規則の取り違えを検出し、式の一致、束縛変数、証人、帰納段階の妥当性は実行時の証明器が検査する。 型の制約は `Any` を経由すると外れるため、除去規則と算術規則は結論の形を `require_shape` で、構文のクラスは子の種類を `__post_init__` で実行時にも検査する。 `gen` は未解消の仮定に自由な変数を一般化できず、`unpack` は局所的な証人が結論や残った仮定へ漏れる場合を拒否する。

### カーネル単体で使う

述語記号を自分で用意すれば、算術のモジュールなしで証明を組み立てられる。次は任意の述語 $P$ について、定数 $c$ を証人にして $({\forall x\,P(x)})\to({\exists x\,P(x)})$ を証明する例である。

```python
from fol_kernel import All, App, Atom, Exists, Imp, Symbol
from fol_kernel import assume, closed, discharge, inst, var, witness

x = var("x")
predicate = Symbol("P", 1)
c = App(Symbol("c", 0), ())
body = Atom(predicate, (x,))
premise, goal = All(x, body), Exists(x, body)
proof = discharge(premise, witness(goal, c, inst(assume(premise), c)))
closed(Imp(premise, goal), proof)
```

`Proof.theories` は証明が使った理論を記録する。一階論理の規則で別の式を導いても記録は引き継がれる。`closed` は仮定や自由変数に加え、許可されていない理論への依存も検査する。引数 `allowed_theories` を省略すると純粋な論理の証明だけを受理する。整数の証明では `PEANO` を明示的に許可する。

## 2. 自然数と算術

`peano_arithmetic.py` はペアノ算術を信頼する理論として追加する。対象言語の自然数項はゼロ $0$ と後者 $S$ で生成する。項には、それらに加えて自由変数と演算記号 $+,\cdot$ が現れる。出発点は $S(a)\ne 0$、後者の単射性、帰納法と、次の再帰方程式である。すべての変数は自然数上を走る。

```math
\begin{aligned}
0+b &= b, & S(a)+b &= S(a+b),\\
0b &= 0, & S(a)b &= b+ab.
\end{aligned}
```

`Naturals.prove()` はこれらから加法・乗法の可換性と結合性、単位元、分配法則、加法の消去律を導く。たとえば $a+b=a+c\Rightarrow b=c$ の帰納段階では、仮定 $S(a)+b=S(a)+c$ を計算規則で $S(a+b)=S(a+c)$ に簡約する。後者の単射性を適用し、得られた $a+b=a+c$ を帰納法の仮定に渡す。 `natural_comparison()` は $a$ に関する帰納法で、任意の $b$ に対する $a=b$、$a<b$、$b<a$ の選言を構成する。大小の枝には差を表す後者 $S(k)$ の証人が入る。

### 多項式で等式を検証する規則

半環の法則と消去律を閉じた定理として検証した後、`balance` は目標 $u=v$ と仮定 $p_i=q_i$ を、多項式の恒等式として比較する。

```math
[u]-[v] = \sum_i s_i [r_i]([p_i]-[q_i]).
```

$r_i$ は自然数項、$s_i$ はメタ言語の整数係数、角括弧は項の多項式展開を表す。負の係数を反対辺に移せば、自然数係数の多項式として

```math
[u]+C=[v]+D
```

が得られる。ここで $C,D$ は各項 $s_i[r_i][p_i]$、$s_i[r_i][q_i]$ を符号に応じて振り分けた和である。各仮定を使うと $C=D$ なので、半環の法則と加法の消去律から $u=v$ が従う。Python の組み込み `int` はこうした多項式の係数や指数に使う。構築対象の整数値は自然数項のペアで表現する。

## 3. 整数と順序

自然数のペア $(a,b)$ を形式差 $a-b$ の代表元とし、

```math
(a,b)\sim(c,d)\quad\Longleftrightarrow\quad a+d=c+b
```

と定義する。 `prove_ordered_domain()` は、この関係の反射性・対称性・推移性と、以下の演算が各成分で代表元の取り替えを許すことを証明する。

```math
\begin{aligned}
(a,b)+(c,d)&=(a+c,b+d),\\
-(a,b)&=(b,a),\\
(a,b)(c,d)&=(ac+bd,ad+bc).
\end{aligned}
```

したがって各演算が商集合 $(\mathbb N\times\mathbb N)/{\sim}$ に降りる。環の単位元は $[(0,0)]$、$[(S(0),0)]$ で、$0\ne 1$ は後者とゼロの非交差から従う。環の法則はすべて商の等号 `ze` で述べる。

厳密順序は次で定義する。

```math
[(a,b)]<[(c,d)]
\quad\Longleftrightarrow\quad
\exists k\in\mathbb N\quad c+b=(a+d)+S(k).
```

代表元の取り替えで同じ $k$ が使える。推移律では、差が $S(k)$、$S(j)$ なら $k+S(j)$ を新しい証人に取る。三分律は交差和 $a+d$ と $c+b$ の自然数上の比較から得る。加法で順序が保存されることには元の証人をそのまま使う。積の正値性では二つの正元を $[(S(i),0)]$、$[(S(j),0)]$ で表し、積が $[(S(j+iS(j)),0)]$ になることを使う。

### 整域性

符号の選言により、任意の元は 0、$[(S(i),0)]$、$[(0,S(i))]$ のいずれかに等しい。$xy=0$ を仮定して符号の選言を二回除去する。$x=0$ と $y=0$ の枝がそれぞれ目標の選言を与える。両方が非零の四つの符号の枝では、代表元を取り換えると $S(i)S(j)=0$ が必要になる。しかし

```math
S(i)S(j)=S(j+iS(j))
```

なので矛盾する。コードは $xy=0\Rightarrow x=0\lor y=0$ を選言の証明として構成する。

### 自然な順序である理由

埋め込み $n\mapsto[(n,0)]$ は単射で、$0,1,+,\cdot$ を保存し、自然数の厳密順序を保存・反映することも検証する。したがってこの順序は自然数の順序をそのまま整数に延長している。

さらに順序環としての順序の一意性も手計算で従う。任意の順序環の順序で $1>0$ であり、加法の単調性からすべての $S(k)\cdot1$ は正、その加法逆元は負になる。$1>0$ は、もし $1<0$ なら $-1>0$ となり、その平方 $1$ が正になることから従う。符号の定理により全整数の正負が決まり、$x<y$ は $0<y-x$ で決まる。この任意の順序に関する一意性は、Python の 35 定理には含めていない。

## 検証の範囲

- `conv` は再帰方程式と等式による合同な書き換えを検査する。自然数の乗法則の途中で使う加法の正規化は、加法則を検証した後に有効にする。その段階では積を一つの変数と同様に扱う。
- 論理の推論規則・変数の代入と、許可する理論の規則・正規化は信頼の基盤に含まれる。証明項は Python の規則呼び出しとして組み立てられ、最後に残る `Proof` オブジェクトは結論と仮定集合を保持する。独立した環境で再検査できる証明木の書き出しは実装していない。
- コードが検証する文はすべて自然数上の一階の文で、整数変数は二つの自然数変数に展開される。商集合の存在と、合同性を満たす演算が商に降りるという一般原理は、この一階の検査の外側で使う。
- カーネルのクラスは読み込み後のサブクラス化を拒否し、`slots=True` で `__dict__` を持たず、`pickle`・`copy`・`__setstate__` による復元も拒否する。`_issue` と `closed` は `Proof` と論理式の型を完全一致で確かめ、項の引数はタプルに限る。`balance` の係数は `int` に限り、証明書の各組は型がちょうど `tuple` のものを一度だけ読む。
- Python のモジュール内の名前やオブジェクトを書き換えれば発行処理を迂回できる。Pyright に依存型検査や証明器自身の健全性の証明を期待する設計ではない。

[Pyright 公式ドキュメントのファイル単位の型検査設定](https://github.com/microsoft/pyright/blob/main/docs/comments.md#file-level-type-controls)

## ライセンス

[MIT License](LICENSE)
