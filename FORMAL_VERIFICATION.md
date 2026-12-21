# Zoo Formal Verification

**93 Lean 4.14.0 modules** containing **709 machine-checked theorems and lemmas**,
with **0 `sorry`**, **0 `admit`**, **0 custom axioms**, and **0 vacuous declarations**.

Every module compiles cleanly via `cd lean && lake build` (exit code `0`) and is
verified by `lean/vacuity.py --strict` and `lean/axioms.py --strict`, confirming
that every theorem rests purely on Lean 4's standard ambient logic (`propext`,
`Classical.choice`, `Quot.sound`).

## Core Zoo Protocol Modules (`lean/Zoo/`)

| Module | Theorems | Specs | Key Invariants |
|--------|----------|-------|----------------|
| `Zoo/ProofOfInference.lean` | 13 | ZIP-0400, HIP-0095, HIP-1472 | Deterministic verification uniqueness, constructive floating-point / rounded non-associativity & mantissa-absorption witnesses, Freivalds challenge completeness, collision-resistant activation-trace Merkle binding |
| `Zoo/EmissionConservation.lean` | 16 | ZIP-0400, HIP-0096, HIP-1472 | Reserve + emitted supply conservation, finite asymptotic supply cap (geometric decay & halving), proportional floor-division reward conservation, slashing burn reduction without underflow |
| `Zoo/DsoByzantineRobustness.lean` | 14 | ZIP-001, ZIP-0401 | Coordinate-wise trimmed-mean & median honest-hull containment under `2f < n`, Multi-Krum quorum honest-majority & intersection under `3f < n`, exact pairwise antisymmetric mask cancellation |
| `Zoo/ZooDaoGovernance.lean` | 14 | ZIP-0017, ZIP-0023, ZIP-0026, ZIP-0027 | Additive homomorphic FHE tally soundness (unweighted, weighted, permutation-invariant), quorum & strict-majority safety, mutual exclusion, timelock delay invariant, linear-stake Sybil split invariance |
| `Zoo/PerLlmChainOrdering.lean` | 12 | ZIP-0400, ZIP-0401, ZIP-0405, ZIP-0418 | Canonical gradient reduction determinism (including non-commutative steps via unique sorted indices), causal DAG acyclicity of attribution graphs, exact 10,000 BPS attribution conservation |
| `Zoo/ExperienceLedger.lean` | 14 | ZIP-001, ZIP-0400 | Append-only hash-chain prefix & index preservation, collision-free history binding, private-tier non-export firewall (ephemeral blocked unconditionally; personal/workspace require valid capability), non-negative reputation & zero-sum GRPO advantage centering |

## Additional Verified Inventory

- **Zoo AI, Agents, Governance, Contracts, Ecology, Data, Token**: `AI/*`, `Agent/*`, `Governance/*`, `Contract/*` (including mechanized `Contract.AMM.swap_preserves_invariant`), `Ecology/Satellite.lean`, `Data/Commons.lean`, `Token/ExperienceLedger.lean`, `Consensus/PoAI.lean`
- **Shared L1 Consensus, Cryptography, Protocol & DeFi Foundations**: `Consensus/*`, `Crypto/*`, `DeFi/*`, `Protocol/*`, `Bridge/*`, `Build/*`, `Compute/*`, `Network/*`, `Trust/*`, `Warp/*`, `GPU/*`
- **Formal Proof Papers (PDF + LaTeX)**: 6 papers at repository root (`proof-of-inference-soundness.pdf`, `proof-of-inference-emission.pdf`, `thinking-chains-soundness.pdf`, `zoo-dao-governance-soundness.pdf`, `zoo-per-llm-chain-soundness.pdf`, `zoo-nft-liquidity-protocol-soundness.pdf`)
- **TLA+ (2 specs)**: `tla/Wave.tla`, `tla/MC_Wave.tla`
- **Halmos (4 symbolic tests)**: `halmos/AMMInvariant.t.sol`, `halmos/LiquidSolvency.t.sol`, `halmos/MarketsSolvency.t.sol`, `halmos/test/FHEInvariant.t.sol`
- **Tamarin (1 protocol proof)**: `tamarin/RNSHybridHandshake.spthy`
- **Property-Based Testing (Go)**: `property/fhe_noise_test.go`

## Build & Verify

```bash
# Lean 4 (4.14.0)
cd lean && lake build
python3 vacuity.py . --strict
python3 axioms.py . --strict

# Static site & canonical proofs.json
cd site && npm ci && npm run build
```

## Links

- Live Site: https://proofs.zoo.ngo
- Machine-Readable Index: https://proofs.zoo.ngo/proofs.json
- Zoo Research Papers: https://papers.zoo.ngo
- Zoo Improvement Proposals: https://zips.zoo.ngo
- Repository: https://github.com/zooai/proofs
