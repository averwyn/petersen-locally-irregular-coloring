# 围长至少为 5 的广义 Petersen 图的局部不规则色指数

[英文首页](README.md) · [论文 PDF](paper/Manuscript.pdf) · [定理依赖图](docs/proof-map.md) · [复现指南](REPRODUCTION.md) · [自动验证](https://github.com/averwyn/petersen-locally-irregular-coloring/actions/workflows/verify.yml) · [下载 v1.0.0](https://github.com/averwyn/petersen-locally-irregular-coloring/releases/tag/v1.0.0)

**定理 1** 给出围长至少为 5 的广义 Petersen 图的分类。除以 GP(7,2) 和 GP(11,2) 为代表的两个同构类需要三种颜色外，其余均恰好需要两种颜色。

## 怎样复核

在仓库根目录使用 Python 3.10 或更高版本，保留断言。

```sh
cd supplement
python -B check.py
python -B access.py 321 10 0
```

默认自动验证检查文件清单、有限证书和一个着色查询。完整模式另测着色程序，并用 Lean 4.37.1 重建和复核 27 个模块。Lean 已覆盖分类结论。引理 3 的互斥性和推论 13 的运行时间分析见论文正文。

## 引用与许可

本稿由 OpenAI Codex 辅助研究、写作和验证，尚未经过期刊同行评议。数学结论请引用论文标题、版本和定理编号。验证软件的引用信息见 [CITATION.cff](CITATION.cff)。

原创 Python、Lean 源码采用 [MIT 许可证](LICENSE-MIT)，适用于 v1.0.0 中内容相同的代码。论文、独立文档、数据和另存的证书保留权利。详见[授权范围](LICENSE)。
