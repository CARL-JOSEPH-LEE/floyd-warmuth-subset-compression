# 两个带标签的点，能还原六个点吗？

**能。可是 Floyd 和 Warmuth 提出的那套规则，无论选哪两个点，连一行都还原不了。** 换一种用法，只要允许十五对中的三对在预测其他位置时参考自己的标签，就能还原所有至少含两个点的合法样本。两对不够。若只要求还原整行、无需兼顾部分样本，零对就够。

**Hexagon 英文预印本**　[The Floyd–Warmuth Subset Compression Scheme near the Sauer Bound](https://hexagonmath.org/2701.00118v1)

[Zhongshu Li](https://hexagonmath.org/users/user_abbd0e08-0f77-45cf-b74a-f015d55821b1) · 2701.00118v1 · [阅读 PDF（10 页）](https://hexagonmath.org/pdf/2701.00118v1) · [下载 LaTeX 源码](https://hexagonmath.org/src/2701.00118v1) · [BibTeX](https://hexagonmath.org/api/bibtex/2701.00118v1) · [引用信息](CITATION.cff)

[仓库版 PDF](manuscript/main.pdf) · [仓库版源码](manuscript/main.tex) · [原始问题](https://mwarmuth.bitbucket.io/pubs/J30.pdf#page=29) · [证明索引](#证明索引) · [本地复现](#本地复现)

## 十个三元组里的反例

六个点编号为 0 至 5。秘密选取下列十组中的一组，组内各点标 1，其余标 0。

```text
012   013   025   034   045
124   135   145   234   235
```

你看过所有标签，只能把其中两个点及其标签传给我。我们都知道这张表。按原规则，若你选了 **01**，我就会把 **2、3** 都标为 1，因为 012 和 013 都在表内。传来的两个标签只用来填写 0 和 1 这两个位置。

为什么任何一对都会失败？每一对都恰好有两个补点。要猜中，真正的三元组必须含这两个补点和原来两点中的一个。这样，四个点里就有了第三个三元组。可从表里一数，**任意四个点里恰好只有两组**。

这张表是已知的六点设计。Pálvölgyi 和 Tardos [讨论过它的无标签压缩](https://arxiv.org/pdf/1811.12471#page=7)，Frankl 等人[给出过模六构造与饱和性论证](https://arxiv.org/pdf/2005.12545#page=4)。本文用它检验允许传标签的指定规则，并给出所需标签依赖程度的精确答案。

## 原问题与结论

Floyd 和 Warmuth 在 [1993 年技术报告](https://tr.soe.ucsc.edu/sites/default/files/technical-reports/UCSC-CRL-93-13.pdf#page=18)和 [1995 年论文第 7.2 节](https://mwarmuth.bitbucket.io/pubs/J30.pdf#page=29)问道，他们的子集压缩方案能否用于所有 VC 维为 $d$ 的极大类？本文给出否定答案。我们沿用原文正式列出的编解码步骤，对至少有 $d$ 个点的样本，恰好保留 $d$ 个互不相同的点及其标签。

**“恰好”很重要。** 在六点例子中，原规则能处理全部 560 种由原行和部分观测位置构成的情形（观测 2 至 5 个点）。如果还允许额外发送一个带标签的单点作为另一种消息，就能给十条完整行分别安排一个不同的单点消息，保留原来的所有点对预测。

极大类指再加任何一行都会使 VC 维超限的类。大小达到 Sauer 上界的类称为最大类。两者的距离可以用缺额来衡量。

$$
D_d(H)=\sum_{j=0}^{d}\binom{n}{j}-|H|.
$$

每次预测，把保留的 $d$ 个点和一个待预测点放在一起，看哪些长度为 $d+1$ 的标签串从未出现。若只缺一个串，原规则就取这个串在待预测点上的相反值。若缺多个串，可以预先固定其中一个，也可以遵循原文的回退规则。两种选择会产生不同的临界值。

| 规则 | 保证成功的范围 | 已构造的失败例 |
| --- | --- | --- |
| 对每组点预先固定一个缺失串 | 缺额至多 1，任意固定选择都成功 | 缺额为 2，任意 $d\ge 3$、$n\ge d+2$，每组点只缺一个串 |
| 原文规则，先检查完整层，再依次考虑标签强制与默认取零 | 缺额为 0 时成功。若每组点只缺一个串，缺额为 1 也成功 | 缺额为 1，任意 $d\ge 5$、$n=d+2$，仅有一组点缺两个串 |

两族反例都是极大类。六点例子另行覆盖 $d=2$，其缺额为 12。上表没有给出二维最小缺额的断言。**一般的线性样本压缩猜想允许另选编解码方法，本文没有否定该猜想。**

## 为什么少一行和少两行会有差别

删去一个坐标，把原来的行投影到其余位置，再单独取出那些在被删位置上两种标签都出现的投影行。两部分的缺额之和正好等于原缺额。当 $0<d\le n$ 且缺额至多为一时，可以删去一个坐标，得到达到上界的投影。已有的[投影定理](https://arxiv.org/pdf/1401.7388#page=11)也能在 VC 维恰为 $d$ 时推出这一步。

难点在于为所有待预测点选出**同一组**保留点。若某个位置没有被指定的缺失串迫使取值，就把它放入保留点并降维。若每个位置都被迫取值，就在最大投影中穿过目标行取一个立方体。逐个翻转立方体的自由坐标，可以证明这些坐标恰好就是迫使被删位置取值的那组点。

缺额为二时，五点上的八个被删顶点已经能让所有三点选择失败。两种分层构造分别增加点数和维数，保留这个反例。至于原文的回退规则，只需在七维立方体中删去一条九顶点路径，就能把失败推进到缺额为一。

## 证明索引

下表中，早期证明链接固定到 Goldbach 仓库里相应文件首次公开的提交。其余链接固定到本仓库已检查过的提交。编号与英文稿一致。

| 位置 | 数学结论与 Lean 源码 |
| --- | --- |
| 第 1 节 | [原文的两步预测规则](https://github.com/CARL-JOSEPH-LEE/floyd-warmuth-subset-compression/blob/752cf9e5033fd53c1d8b7aec3cfec51eb290f412/Paper/Decoder.lean#L13-L57) · [成功、失败和极大性](https://github.com/CARL-JOSEPH-LEE/floyd-warmuth-subset-compression/blob/752cf9e5033fd53c1d8b7aec3cfec51eb290f412/Paper/Decoder.lean#L59-L84) |
| 命题 2.1 | [三点投影与所有点对失败](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b75ee1c1ab5bf68fb903df311a235820da4db863/lean/Conjectures/SampleCompression/LabelSensitivity/SubsetSix.lean#L91-L126) · [极大性](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b75ee1c1ab5bf68fb903df311a235820da4db863/lean/Conjectures/SampleCompression/LabelSensitivity/SubsetSix.lean#L180-L193) · [六点设计与坐标对应](https://github.com/CARL-JOSEPH-LEE/floyd-warmuth-subset-compression/blob/752cf9e5033fd53c1d8b7aec3cfec51eb290f412/Paper/Six.lean#L9-L29) · [只还原整行的对照](https://github.com/CARL-JOSEPH-LEE/floyd-warmuth-subset-compression/blob/752cf9e5033fd53c1d8b7aec3cfec51eb290f412/Paper/Repair.lean#L46-L57) · [允许单点消息的情形](https://github.com/CARL-JOSEPH-LEE/floyd-warmuth-subset-compression/blob/752cf9e5033fd53c1d8b7aec3cfec51eb290f412/Paper/Sizes.lean#L10-L34) |
| 命题 2.2 | [标签依赖的定义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b75ee1c1ab5bf68fb903df311a235820da4db863/lean/Conjectures/SampleCompression/LabelSensitivity/Rule.lean#L11-L28) · [两对预测受迫](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b75ee1c1ab5bf68fb903df311a235820da4db863/lean/Conjectures/SampleCompression/LabelSensitivity/Forced.lean#L31-L48) · [下界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b75ee1c1ab5bf68fb903df311a235820da4db863/lean/Conjectures/SampleCompression/LabelSensitivity/SixLower.lean#L117-L151) · [最优解码器](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b75ee1c1ab5bf68fb903df311a235820da4db863/lean/Conjectures/SampleCompression/LabelSensitivity/SixCover.lean#L10-L91) · [论文表格逐项对应](https://github.com/CARL-JOSEPH-LEE/floyd-warmuth-subset-compression/blob/752cf9e5033fd53c1d8b7aec3cfec51eb290f412/Paper/Repair.lean#L10-L44) |
| 第 3 节 | [上界递推](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f7d10fe4c3c9602bceb013d55b477596bf611512/lean/Conjectures/SampleCompression/MissingWordDefect/Faces.lean#L176-L194) · [投影和双纤维计数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f7d10fe4c3c9602bceb013d55b477596bf611512/lean/Conjectures/SampleCompression/MissingWordDefect/Faces.lean#L196-L249) · [缺额分解恒等式](https://github.com/CARL-JOSEPH-LEE/floyd-warmuth-subset-compression/blob/752cf9e5033fd53c1d8b7aec3cfec51eb290f412/Paper.lean#L33-L42) · [投影缺额不增](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f7d10fe4c3c9602bceb013d55b477596bf611512/lean/Conjectures/SampleCompression/MissingWordDefect/Faces.lean#L293-L340) · [最大类的投影](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f7d10fe4c3c9602bceb013d55b477596bf611512/lean/Conjectures/SampleCompression/MissingWordDefect/Faces.lean#L352-L396) |
| 引理 3.1、3.2 | [立方体与计数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f7d10fe4c3c9602bceb013d55b477596bf611512/lean/Conjectures/SampleCompression/MissingWordDefect/Sandwich.lean#L47-L146) · [最大投影](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f7d10fe4c3c9602bceb013d55b477596bf611512/lean/Conjectures/SampleCompression/MissingWordDefect/Sandwich.lean#L149-L173) · [立方体外的预测](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f7d10fe4c3c9602bceb013d55b477596bf611512/lean/Conjectures/SampleCompression/MissingWordDefect/Sandwich.lean#L203-L247) |
| 定理 1.1 第一部分 | [允许的样本](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f7d10fe4c3c9602bceb013d55b477596bf611512/lean/Conjectures/SampleCompression/MissingWordDefect/Sandwich.lean#L186-L201) · [锁定与角点](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f7d10fe4c3c9602bceb013d55b477596bf611512/lean/Conjectures/SampleCompression/MissingWordDefect/Decoder.lean#L15-L104) · [恢复所有允许的样本](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f7d10fe4c3c9602bceb013d55b477596bf611512/lean/Conjectures/SampleCompression/MissingWordDefect/Decoder.lean#L120-L173) · [唯一缺失串的推论](https://github.com/CARL-JOSEPH-LEE/floyd-warmuth-subset-compression/blob/752cf9e5033fd53c1d8b7aec3cfec51eb290f412/Paper/Decoder.lean#L86-L99) |
| 定理 1.1 第二部分与引理 4.1 | [五点反例](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f7d10fe4c3c9602bceb013d55b477596bf611512/lean/Conjectures/SampleCompression/MissingWordDefect/Seed.lean#L9-L53) · [分层与嵌套](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f7d10fe4c3c9602bceb013d55b477596bf611512/lean/Conjectures/SampleCompression/MissingWordDefect/Extension.lean#L14-L121) · [两个扩展方向](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f7d10fe4c3c9602bceb013d55b477596bf611512/lean/Conjectures/SampleCompression/MissingWordDefect/Extension.lean#L147-L245) · [原规则失败](https://github.com/CARL-JOSEPH-LEE/floyd-warmuth-subset-compression/blob/752cf9e5033fd53c1d8b7aec3cfec51eb290f412/Paper/Decoder.lean#L101-L117) |
| 定理 1.1 第三部分 | [七点路径反例](https://github.com/CARL-JOSEPH-LEE/floyd-warmuth-subset-compression/blob/752cf9e5033fd53c1d8b7aec3cfec51eb290f412/Paper/Fallback.lean#L11-L28) · [递推构造](https://github.com/CARL-JOSEPH-LEE/floyd-warmuth-subset-compression/blob/752cf9e5033fd53c1d8b7aec3cfec51eb290f412/Paper/Lift.lean#L29-L107) · [所有维数至少为五的情形](https://github.com/CARL-JOSEPH-LEE/floyd-warmuth-subset-compression/blob/752cf9e5033fd53c1d8b7aec3cfec51eb290f412/Paper/Lift.lean#L109-L130) · [原规则与固定选择的区别](https://github.com/CARL-JOSEPH-LEE/floyd-warmuth-subset-compression/blob/752cf9e5033fd53c1d8b7aec3cfec51eb290f412/Paper.lean#L11-L30) |

六点例子的原始证明按有序对计数，所以代码中的 6 对应文中的 3 个无序对。位掩码转成文中编号时，先翻转第 0、2、4 位，再依次将六个旧位置映到 0、1、4、2、5、3。一般维数的证明中，`small U k` 表示大小严格小于 $k$ 的子集族，取 $k=d+1$ 就得到 Sauer 计数。

## 本地复现

安装 [Lean 工具链管理器 elan](https://github.com/leanprover/elan) 和 Git 后，在终端依次运行以下命令。

```sh
git clone https://github.com/CARL-JOSEPH-LEE/floyd-warmuth-subset-compression.git
cd floyd-warmuth-subset-compression
lake exe cache get
lake build
lake env lean Audit.lean
```

仓库锁定 Lean 4.36.0 和 [Mathlib 版本](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。依赖缓存可缩短首次构建时间。无需 Goldbach 账号、私有库或额外求解器。部分原始文件直接导入了 Mathlib，新版 Lake 会提示迁移模块写法。为便于核对首次公开的证明，保留了这些文件的原文。

[公理审计](https://github.com/CARL-JOSEPH-LEE/floyd-warmuth-subset-compression/blob/752cf9e5033fd53c1d8b7aec3cfec51eb290f412/Audit.lean#L1-L158)逐一检查 119 条公开定理。审计结果只涉及命题外延、经典选择与商类型健全性，部分定理不依赖公理。有限验证使用 Lean 内核归约。代码检查的是精确定义的命题，原始文献的解读与学术优先权仍需读者独立判断。

英文稿的 [LaTeX 源文件](manuscript/main.tex) 自包含。安装 [Tectonic](https://tectonic-typesetting.github.io/) 后运行 `tectonic manuscript/main.tex` 即可重新排版。

## 来源与许可

Goldbach 的两次早期证明分别为[六点标签依赖](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b75ee1c1ab5bf68fb903df311a235820da4db863)和[缺失串与缺额](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/f7d10fe4c3c9602bceb013d55b477596bf611512)。相关源文件逐字节保留在 `Conjectures` 目录。新增的原文解码器、坐标对应、七点反例、维数提升与统一结论位于 `Paper` 目录及 `Paper.lean`。

研究、证明开发、文献检索、撰稿与修订使用了人工智能辅助。感谢 [Our Goldbach 社区](https://www.goldbach.tech/)提供研究和证明验证平台，感谢 Lean 与 Mathlib 的贡献者。早期证明的出处见[来源说明](NOTICE)。

英文预印本于 2027 年 1 月 1 日在 Hexagon 公开，采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 许可。仓库代码采用 [Apache 2.0](LICENSE) 许可。引用形式化证明时，请注明所用的 Git 提交哈希。

## Palomar 核验版本

本分支将论文配套代码迁移到 Lean 模块系统。上文的历史链接、文件哈希及原样保留的说明均对应[迁移前的版本](https://github.com/CARL-JOSEPH-LEE/floyd-warmuth-subset-compression/tree/bd911802f28709bf874fcb322f403ef0f5e017ae)。

核验范围见[独立命题](Challenge.lean)、[证明入口](Solution.lean)和[来源与范围说明](formalization.yaml)。命题文件按核验规范留空。证明入口单独导入已证明的模块，不导入命题文件。

```sh
lake exe cache get
lake build Challenge Solution
```
