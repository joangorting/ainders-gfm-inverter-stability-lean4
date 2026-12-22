# Authors and AI Contributions

## Human Author & Maintainer
- **Anders Houlberg** (ORCID: `0009-0001-5943-3957`, `anders@ainders.dk`, Ainders Math Lab, Copenhagen, Denmark) — Problem conception, scientific direction, model selection, verification oversight, and repository maintenance.

## AI Research & Verification Assistance
- **Ainders Math Lab Agent Workflow (Anton / Joan, Antigravity CLI on Gemini / Antigravity agent runtime; exact model build ID not exposed in session):** Proof engineering, Clarabel SDP/SOS certificate synthesis, exact rational rounding, Lean 4.36.0 formalization, and manuscript drafting under human direction.
- **Claude Opus 5.6 (`claude-opus-5-6` via Claude Code CLI):** Power-systems Lyapunov architecture consultation and zero-prior-context blind hostile auditing of staged release candidates, culminating in a final sign-off audit (`0` blockers, `0` major findings).
- **GPT-6.3-Astra (`gpt-6.3-astra`, reasoning effort `xhigh` via Codex CLI):** Independent external cross-family zero-prior-context final sign-off audit on the exact same frozen Lean source files (`0` blockers, `0` major findings).

All 16 Lean modules in `Solution` are machine-checked from scratch by Lean 4.36.0 and `leanchecker --fresh`, and the three flagship `Challenge`/`Solution` theorems together with their full transitive dependency closure (36 exported targets, 43,664 declarations) are additionally replayed by `nanoda_bin` and `con-ron --verified`, with zero trust in any AI model or floating-point solver.
