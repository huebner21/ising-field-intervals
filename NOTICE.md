# Attribution and dependencies

Critical intervals from field moments of the Ising model  
Copyright 2026 K. Hübner

The Lean project uses [Lean](https://github.com/leanprover/lean4) and [mathlib](https://github.com/leanprover-community/mathlib4). The toolchain and dependency revisions are recorded in [lean-toolchain](Lean/lean-toolchain) and [lake-manifest.json](Lean/lake-manifest.json). These dependencies are installed separately and retain their own licenses.

[Alternation.lean](Lean/Alternation.lean) is shared with K. Hübner’s [multigrid companion](https://github.com/huebner21/lottes-optimal-polynomial/tree/c585271b101a18014f8c077efe5068a20796b476), whose original code is licensed under Apache 2.0. The optional [bridge](Bridge/README.md) uses that project separately.

The coefficient checks read the [34-row table by J. Li, Y. Li, Y. Qi and H.-Y. Sun](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4/data/b_nk_n1_to_34.csv), supplied by the person running the checks. The table remains external. The paper cites the original sources and includes the authorship and AI disclosure in Appendix B.
