# Hurwitz zeta products / 赫尔维茨 ζ 函数乘积的秩

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25277983.svg)](https://doi.org/10.5281/zenodo.25277983)

**2026-12-16 · 公开研究稿 v2 · Lean 4.34.1**

## 先看结果

* 中文稿 [8 页 PDF](docs/Hurwitz-Rank-ZH.pdf)；英文稿 [6 页 PDF](docs/HurwitzProductRank.pdf) 及 [XeLaTeX 源码](docs/HurwitzProductRank.tex)。
* [Hamahata 2020 定理 2.3：一页无条件反例](docs/Hamahata-2-3-ZH.pdf)。原文第 430–432 页没有整节通用的分母互素约定。数字 10 是无条件上界；9 是用秩公式进一步得出的维数。反例针对定理 2.3 的印刷表述，不针对明确要求两两互素的猜想 5.2。
* [Lean 输出：可读的完整类型及逐项公理](evidence/audit.log)；[包含隐式参数和宇宙层级的展开类型](evidence/expanded.log)；[源文件扫描和公理核验](evidence/checks.log)；[构建记录](evidence/build.log)。
* [有限代数测试](tests/rank_check.py) 与 [输出](tests/verification.log)。402 组模素数秩检查、3,483 组三因子充要条件检查。这些测试不能取代超越性证明或 Lean 核验。

**核验边界。** 五个指定目标都有 Lean 证明。除无条件部分外，证明以两个命题的证明为参数，不把它们声明成公理。上游的完整算术张量几何（ATG）证明没有在这里重新编译。Lean 核验的是从这些明确前提出发的蕴涵，不是已经独立获得的无条件首证。第 6 节的定量逼近推论、推论 4 的容斥计数以及从多对数导子重推 L 值独立性的另一条书面路线未单独形式化。没有发表、优先权或同行评审声明。

## 主结果和证明入口

下列声明均在命名空间 `HurwitzRank` 中。表中“二输入”是下节的两个上游命题；分母、权重以及域的常规假设以 [Audit.lean](Audit.lean) 的实际输出为准。

| 声明 | 文件 | 额外超越性输入 |
|---|---|---|
| `theorem1`：任意有限多块联合的精确秩 | [Rank](HurwitzRank/Rank.lean) | 二输入 |
| `rank_upper_bound`：秩上界 | [Rank](HurwitzRank/Rank.lean) | 无 |
| `strong_chowla_milnor`：加上常数 1 | [Results](HurwitzRank/Results.lean) | 二输入 |
| `hamahata_5_2`：正阶多伽马函数乘积 | [Results](HurwitzRank/Results.lean) | 二输入 |
| `strong_hamahata`：非空块加 1，允许分母 2 | [Results](HurwitzRank/Results.lean) | 二输入 |
| `theorem5`：满秩充要条件 | [Criterion](HurwitzRank/Criterion.lean) | 二输入 |
| `theorem5_necessary`：两个必要条件 | [Criterion](HurwitzRank/Criterion.lean) | 无 |
| `hamahata_2_3_counterexample`：分母 12 和 12 | [Counterexample](HurwitzRank/Counterexample.lean) | 无 |
| `tau_transcendental`：2πi 的超越性 | [Base](HurwitzRank/Base.lean) | 无；局部编译上游 Lindemann–Weierstrass 证明 |
| `from_assembly_types`：接口适配 | [Bridge](HurwitzRank/Bridge.lean) | 输入上游两个 .assembled 的**类型** |

[Counterexample.lean](HurwitzRank/Counterexample.lean) 只需 Fourier 和 Mathlib。它用对称平方证明任意四个数的乘积至多张成十维，核对 144 次分圆多项式在 ℚ 上不可约并证明 10·2² < φ(144)。无需计算 Hurwitz 值。原始条件见 [Hamahata, Kyushu J. Math. 74 (2020), pp. 430–432, 438](https://www.jstage.jst.go.jp/article/kyushujm/74/2/74_429/_pdf/-char/en)。强 Chowla–Milnor 表述见 [Gun–Murty–Rath (2011), p. 1342](https://doi.org/10.4153/CJM-2011-034-2)。

## 明确的上游输入

固定提交 [openai/math 0a7d702ba75db81ba09de7600adeefcd637588c1](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean)。`oai/` 包含从该提交的 `lean/` 原样提取的 105 个传递依赖源文件及许可证，不含任何自行重写的替代声明。见 [源文件比对](evidence/source-audit.log)。其中 84 个用于主证明，其余 21 个用于接口适配。

```lean
(hd : DirichletOver F1) (hτ : tatePeriod ∈ F1)
```

1. `DirichletOverOne` 是 `DirichletOver F1` 的定义性别名。证明实际使用其 `.all` 投影（全体 DLIndex 上的代数独立性），不用 `.nontriv`。指数 n ≥ 2，本原特征 χ 的正整数导子可为 1，且 χ(−1) = (−1)^(n−1)。定义见 [Index](oai/OAI/NumberTheory/Transcendence/MixedTate/Dirichlet/Index.lean)、[Over](oai/OAI/NumberTheory/Transcendence/MixedTate/Dirichlet/Over.lean) 与 [OverOne](oai/OAI/NumberTheory/Transcendence/MixedTate/OverOne.lean)。
2. [tatePeriod](oai/OAI/NumberTheory/Transcendence/Shared/TatePeriod.lean) 是复数 2πi。给出 [OneKummerTheory](oai/OAI/NumberTheory/Transcendence/MixedTate/OneKummer.lean) 后，`logField_le_F1`、`mem_logField` 和 `exp_tatePeriod` 即得 hτ。适配证明 [Bridge.lean](HurwitzRank/Bridge.lean) 已实编；它并不声称证明了两个 .assembled 声明本身。
3. 书面证明用导子输入 (V) 解释独立性来源；Lean 直接接入其上游的 Dirichlet 结论，再自行证明 2πi 与该 L 值族联合代数独立。显式传入的命题不会显示在 `#print axioms` 中，必须和完整类型一起看。所有审计声明仅依赖 Lean 的 `propext`、`Classical.choice`、`Quot.sound`。

**上游重编止损。** 官方仓库此提交的说明建议按需编译。当时公开 GitHub Releases API 返回空列表，Actions artifacts API 返回 total_count=0，在该仓库未找到可用的官方预编译 OAI .olean 包；这不等于证明任何地方都不存在缓存。Mathlib 有单独的官方缓存，本工程使用了它。完整 `Proofs.CommonPeriodFields` 有超过 3,600 个 OAI 传递模块，本机约 9.7 GiB 内存，早先尝试全量路径时 `Geo.Topos.Rpush` 和 `Geo.Log.DR` 遇到内存不足，故停止该路径。这里仅编译上述精确子集和自写代码。不需要构建 CommonPeriodFields 即可复核本包。

## 对照原文与 Lean

* 纸面的 X 是正规化值：Lean 的 `X` 为原始 Hurwitz 值，`NX` 才是 q⁻ᵏ X；`blockValue` 和 `values` 用后者。模 1 的唯一类在 UnitAddCircle 中以 0 表示，等同 1。来自不同块的非零有理缩放不改变秩。
* 特征标签 `rowD` 把临界项写在唯一的 Tate 变量（指数 k），把非临界项写在上游原始 `DLIndex` 变量（指数 1）。相乘对应指数相加，故一个有限支撑向量同时编码纸面签名的前两项。最后一项是 `rowC` 的乘积，即临界特征限制到模数的分圆作用。
* `Aut K` 取 ℂ 上固定 K 的全部自同构。它们在 N 次单位根上的像恰为 Gal(K(ζ_N)/K)：分圆扩张上的自同构可固定一组超越基后延拓到代数闭包。以这个像代替选定最小公倍数 N，不影响两个限制特征的相等性。[Cyclotomic](HurwitzRank/Cyclotomic.lean) 核对幂作用及降模相容性，`signGroup` 是对角像与指定的符号元共同生成的子群。
* [Orbit](HurwitzRank/Orbit.lean) 用自同构轨道表示 K-秩；[Rows](HurwitzRank/Rows.lean)、[Blocks](HurwitzRank/Blocks.lean)、[Signature](HurwitzRank/Signature.lean) 处理行变换和单项式独立性。[Relation](HurwitzRank/Relation.lean) 把签名相等化为指数相等和对角限制相等；[Sufficiency](HurwitzRank/Sufficiency.lean)、[EvenNec](HurwitzRank/EvenNec.lean)、[SignNec](HurwitzRank/SignNec.lean) 分别处理充分性和两条必要性。
* `psi` 是实函数 x ↦ log Γ(x) 的导数。结论用 `iteratedDeriv` 和真实的 Γ 函数，而非以右端的 Hurwitz 值定义多伽马函数。[DigammaSeries](HurwitzRank/DigammaSeries.lean)、[Digamma](HurwitzRank/Digamma.lean)、[Products](HurwitzRank/Products.lean) 给出正阶恒等式及其乘积形式。

## 构建与复核 / Build & reproduce

建议 Linux 或 WSL。需要 Bash、Git、Python 3.10+ 和 [elan](https://lean-lang.org/install/)，可联网下载固定工具链和依赖，并留出 Mathlib 缓存所需空间。压缩包不含二进制 .olean、Lean 可执行文件或 Mathlib 仓库。不要在 GitHub 项目中执行来历不明的脚本，复核脚本后在单独的新目录执行：

```sh
cd Hurwitz-Rank-Verified
sha256sum -c SHA256SUMS
bash bootstrap.sh
```

`bootstrap.sh` 只用于全新目录：取得固定的 Mathlib 版本，复用其依赖目录，获取官方 Mathlib 编译缓存，随后调用 `verify.sh`。若已有锁定版本的本地 Mathlib（例如已展开的官方归档），可不用引导脚本，直接在工程根目录操作：

```sh
# mathlib/ must be the tree at d13f23b723b8a846827a245b89c10fc7d3f11612.
# The following two setup lines are only for a fresh .lake directory.
mkdir -p .lake mathlib/.lake/packages
ln -s ../mathlib/.lake/packages .lake/packages
export LEAN_NUM_THREADS=2
(cd mathlib && lake exe cache get)   # skip if the cache is already present
bash verify.sh
```

核心命令（依赖已就绪）：

```sh
lake build
lake env lean Audit.lean
lake env lean Expanded.lean
python3 tests/rank_check.py
```

`verify.sh` 将这四项的输出写入 `run/`；额外核对十条公理输出、所有构建源文件中的禁用标记，并与随包的有限测试输出逐字节比较。首次 `lake build` 只导入所需的 OAI 模块，不要另建一个依赖原仓库全部模块的目标。若 Linux 出现 mmap 限制，可参考上游 [Lean README](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/README.md) 中的 GLIBC_TUNABLES 建议。

本次实际构建使用上述第二条路径：Lean 4.34.1 Linux 官方发行包、已核对固定源归档的 mathlib4 和八个锁定依赖、Mathlib 官方缓存。先从空的本地工程构建目录编译 84 个 OAI 文件及核心定理（[4455 项任务日志](evidence/core-build.log)）；再加入接口适配所需的 21 个 OAI 文件，执行同一项目的增量构建与审计（[最终日志](evidence/build.log)）。任务数包含已缓存的依赖任务，不是新证明的数量。未在这里重跑 `bootstrap.sh` 的远端 Git 抓取流程。工具版本见 [versions.txt](evidence/versions.txt)。

## 上游文件、依赖及可选检查

[reference/upstream](reference/upstream/) 中是供查阅的上游完整文件，不是冒充完整上游构建的删节版本。它们不构成第二套可单独编译的依赖树。具体位置相对于 `reference/upstream/lean/OAI/NumberTheory/Transcendence/`：

* `Proofs/CommonPeriodFields.lean` 403–416 行：`PolylogVelocityTheorem.assembled` 与 `DirichletOverOne.assembled`；430–435 行：`OneKummerTheory.assembled`。
* `MixedTate/Dirichlet/Velocity.lean` 82–110 行：`PolylogVelocity` 和定理。权重 k ≥ 2；导子族按 σ 标记；F1 在常数域，两个导子之差在 mzvField 上取零。公式使用 σξ = η、代数且有限阶的单位 ξ，在 d+1 = k 时才有非零项。其 assemblyStep 的依赖是 FreeLine、GeometricGeneric、HComparisonTheorem、ShortF1、PathConjugates、Hoffman.Realization。
* `MixedTate/Dirichlet/Proof.lean` 129–241 行：多对数导子到非临界 Dirichlet L 值独立性。`Over.lean`、`Index.lean`、`../OverOne.lean`、`../OneKummer.lean` 提供接口和定义。
* `CurvePeriods/ApproximationAndSubspace.lean` 184–200 行：只供书面定量推论使用。

[reference/InputAudit.lean](reference/InputAudit.lean) 和 [reference/AssemblyInputs.lean](reference/AssemblyInputs.lean) 是供具备**完整上游**构建的人分别运行的附加检查，没有在此执行，不属于默认目标。前者询问完整声明，后者直接传入两个上游组装结果。它们不同于**本地已经执行**的根目录 Audit.lean 和 Expanded.lean。OpenAI 原始 Lean 文件的 Apache-2.0 许可证附在 [oai/LICENSE](oai/LICENSE) 和 [reference/upstream/LICENSE](reference/upstream/LICENSE)。

## 排版源码

在 `docs/` 下运行两次 `xelatex -no-shell-escape -halt-on-error HurwitzProductRank.tex`。中文版使用 `python3 makepdf.py` 和 `python3 makecounter.py`，依赖 reportlab、fonttools、matplotlib，以及 Linux 的 Noto Sans CJK Regular/Bold 字体集合（路径见脚本）。中文稿和独立反例的 PDF 均已附上；排版软件与 Lean 构建无关。
