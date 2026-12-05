# Goldbach E8 Problem

稀疏整数集上三次多项式的八阶碰撞计数研究资料。

- [研究报告 PDF](report.pdf)与 [LaTeX 源码](report.tex)。
- [平移平均定理的 Lean 形式化](lean/GoldbachAverageTheorem.lean)和[平移支撑计数等价性](lean/GoldbachAverageLiteralShift.lean)。
- [报告引用的研究笔记](references/)。

固定支撑原题的统一五次方上界仍未解决。平移平均定理对一个整数模板的任意 K² 个不同实平移成立，Lean 定理从源码核验的具体步骤如下。

```powershell
cd lean
lake env lean --version
lake exe cache get
lake env pwsh -NoProfile -File ../tools/verify_cubic_translation_mean.ps1
```

Lean 与 Mathlib 版本由仓库配置锁定。报告包含已证明的结论、条件性结果、反例及开放问题，具体假设见报告正文。
