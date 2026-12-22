# Lean 4.36.0 Verified Exact Rational-SOS Stability Certificates for Grid-Forming Inverter Power Grids

Self-contained **Lean 4.36.0 / Mathlib v4.36.0** formalization proving certified Regions of Attraction (RoA), Lebesgue-volume RoA expansion over Classical/Network Energy Functions (CEF/NEF), global ODE solution existence, zero pole-slipping, uniform exponential convergence, and certified bolted 3-phase Critical Clearing Time (CCT) lower bounds directly on the exact transcendental `Real.sin`/`Real.cos` nonlinear ODEs across three illustrative exact-rational Bornholm/North Sea-class per-unit benchmarks:

1. **Pillar 1 (`GFMGrid.single_gfm_roa_and_cct`) — Single-GFM-to-Infinite-Bus (SMIB) VSM Swing System:**
   - Lossless SMIB model (`M = 2/125, D = 9/50, P_max = 4/3, P_m = 4/5`, `δ₀ = arcsin(3/5)`), exact algebraic circle lifting `(u, v) = (sin θ, 1 - cos θ)` (`u² + v² = 2v`, following Anghel–Milano–Papachristodoulou 2013), degree-4 exact rational Putinar-SOS certificate (`c₁ = 96/100`).
   - **Lean kernel-verified Lebesgue RoA expansion:** `> 3×` (`+200%+`) over `CEF_RoA_1` inside the physical frequency band `|ω| ≤ 5π` rad/s (±2.5 Hz) (`3.11×` via 98 disjoint boxes vs 100-slice outer cover) and `> 4×` (`+300%+`) on `|θ| < π` (`4.77×` via 162 boxes). *(Non-verified floating-point numerical ratios: `3.78×` physical = `135.83` vs `35.94`; `6.42×` full = `230.56` vs `35.94`.)*
   - **Lean kernel-verified CCT (no post-fault line trip):** `≥ 430 ms` (`43/100 s`), strictly beating the CEF which is kernel-proved to fail at `375 ms` (`3/8 s`) (exact numerical CEF CCT `372.15 ms`; DOP853 numerically simulated CCT `440.72 ms`, `97.6%` certified).

2. **Pillar 2 (`GFMGrid.hybrid_sat_gfm_roa_and_cct`) — SMIB 3-Mode Circular Current-Saturated GFM Inverter:**
   - Lossless SMIB with globally Lipschitz circular current limiter `‖i‖ = (2/X)|sin(δ/2)| ≤ I_max = 6/5` (`X = 3/4`, continuous switching at `|sin(δ/2)| = 9/20`, `δ₀ = 2 arcsin(7/25)`, `P_m = 448/625`), exact half-angle lifting `(u, v) = (sin(θ/2), 1 - cos(θ/2))`, common degree-4 Putinar-SOS certificate across all 3 operating modes (`c₂ = 19/20`).
   - **Lean kernel-verified Lebesgue RoA expansion:** `> 5×` (`+400%+`) over `CEF_RoA_2` inside `|ω| ≤ 5π` rad/s (`5.27×` via 122 disjoint boxes vs 100-slice outer cover). *(Non-verified floating-point numerical ratios: `7.92×` physical = `110.64` vs `13.97`; `9.91×` full = `138.41` vs `13.97`.)*
   - **Lean kernel-verified Saturated CCT:** `≥ 328 ms` (`41/125 s`), strictly beating the Saturated CEF which is kernel-proved to fail at `235 ms` (`47/200 s`, `+93 ms` / `+39.6%` verified gain; exact numerical Saturated CEF CCT `229.59 ms`; DOP853 numerically simulated CCT `338.93 ms`, `96.8%` certified).

3. **Pillar 3 (`GFMGrid.twobus_3d_gfm_roa_expansion`) — Irreducible 3D Coupled 2-Bus Unequal-Damping 100% GFM Network:**
   - Genuine two-bus 100% GFM network (no infinite bus; lossless tie-line `P₁₂ = 4/3`; no current limiting; no CCT theorem): Bus 1 (Sending / Offshore Wind GFM Cluster, exporting `P_m1 = +4/5`, `M₁ = 1/50, D₁ = 3/10`, `D₁/M₁ = 15`) coupled to Bus 2 (Receiving / HVDC-GFM Export Station, absorbing `P_m2 = -4/5`, `M₂ = 1/100, D₂ = 1/20`, `D₂/M₂ = 5`).
   - **Lean kernel-verified 3D Lebesgue RoA expansion:** `> 4×` (`+300%+`) over `NEF_RoA_3` (`4.20×` via 324 disjoint 3D boxes vs 100-slice outer cover). *(Lean 3D boxes extend to `|ω₁| ≤ 26`, `|ω₂| ≤ 23.50` rad/s, not restricted to `±2.5` Hz. Non-verified floating-point numerical ratios: `10.93×` full = `~5,105` (grid `5,104.66`) vs `467.02`; `5.65×` inside the exact physical band `|ω₁|, |ω₂| ≤ 5π` rad/s = `~2,640` (grid `2,639.86`).)*

## Certified Qualitative Decay Rates

Because the SOS optimization prioritized maximal RoA volume and CCT (with a small dissipation margin `ε_D` and a coarse global upper bound on `V`), the kernel-certified uniform exponential convergence rates are strictly positive qualitative rates (`α₁ ≈ 3.23 × 10⁻⁹ s⁻¹`, `α₂ ≈ 1.04 × 10⁻⁹ s⁻¹`, `α₃ ≈ 5.73 × 10⁻⁷ s⁻¹`) that prove asymptotic convergence to equilibrium but do **not** certify practical settling times. Furthermore, larger Lebesgue volume does not imply set-theoretic containment of the entire closed CEF/NEF well (which includes the UEP saddle itself; 0.03% (Pillar 1), 0.07% (Pillar 2), and 0.23% (Pillar 3) of the closed well near the UEP lies outside `{V ≤ c}`).

## Verification Guarantees & Repository Layout

- **Zero `sorry`** in `Solution` and `GFMGrid` (only `Challenge.lean` contains the three specification stubs).
- **Zero `native_decide`, `ofReduceBool`, `unsafe`, `partial`, `@[extern]`, or `Float`** anywhere in the Lean proof chain.
- **Standard Lean axioms only:** `[propext, Classical.choice, Quot.sound]`.
- **Exact integer PSD Gram certification (`GFMGrid/CholeskyNat.lean`):** All 20 SOS Gram blocks (136 rows total, max dimension `16×16`) are certified positive semidefinite in pure natural-number arithmetic via a scaled Cholesky approximation (`S = 2^30`, `S^2 = 2^60`, `DEN = 1`) with an exact integer diagonal-dominance check on the symmetric residual (`E = 2^60 W - R R^T`).
- **Self-contained Lean package (`repo/`):** Fetch prebuilt Mathlib oleans (`lake exe cache get`) and build via `lake --wfail build Solution && lake --wfail build`.
- **Reproducibility & Toolchain Details:** `lean`, `lake`, `leanchecker`, `leanexport`, `nanoda_bin`, and `con-ron` come from the pinned `leanprover/lean4:v4.36.0` Palomar verification toolchain (exact binary SHA-256 digests recorded in `verify_r6/sanitized_receipts/toolchain.log`). Python scripts require `numpy`, `scipy`, `matplotlib`, and `pyyaml`. Deterministic PDF rebuilds use `SOURCE_DATE_EPOCH=1797940800 tectonic -X compile dk6_energinet_gfm_sos.tex`. Validate `formalization.yaml` against `../docs/v0.4.schema.json` via `~/venvs/math/bin/python ../scripts/validate_formalization_yaml.py` (receipt in `../docs/formalization_schema_check.log`).
- **External companion suite (outside `repo/` in the release bundle):**
  - `../scripts/verify_all.sh` — 8-gate multi-checker verification driver (`SHA256SUMS.txt` + Git dep locks, clean `lake --wfail build`, `#print axioms`, `leanchecker --fresh -v Solution`, isolated `Challenge.lean` + 36-target `leanexport`, `nanoda_bin` strict allowlist, `con-ron --verified --jobs=2`, local unsandboxed `lake comparator --inadvisably-no-sandbox` diagnostic with `external_kernels: {}`, `../scripts/Fidelity.lean`, and `../scripts/negative_controls.sh` 9/9 controls). Note: local `lake comparator` runs with `--inadvisably-no-sandbox` and `external_kernels: {}` strictly as a local default-kernel diagnostic; independent kernel verification is provided by `leanchecker --fresh`, `nanoda_bin`, and `con-ron --verified`.
  - `../scripts/compute_numerical_benchmarks.py` & `../certs_exact.json` — exact rational certificate archive and independent floating-point (non-verified) area/volume & DOP853 CCT simulator with grid-convergence checks.
  - `../paper/` — deterministic Tectonic manuscript & relative-path figure script.
  - `../docs/PRIOR_ART_AUDIT.md` — dated prior-art audit dossier.

## Honest Modeling Scope & AI Disclosure

All parameters are illustrative exact-rational p.u. values (not proprietary Energinet grid telemetry). Inner LC-filter EMT transients, DC-link dynamics, reactive-power/voltage droop, resistive losses, post-fault line trips, and GFL/PLL dynamics are outside scope. Proof engineering, certificate synthesis, and adversarial auditing used AI assistants (`Antigravity CLI`, `claude-opus-5-6`, and external cross-family zero-prior-context final sign-off by `gpt-6.3-astra`) under human direction by Anders Houlberg (see `AUTHORS.md` and `formalization.yaml`); zero AI outputs are trusted by the verification chain.
