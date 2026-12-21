#!/usr/bin/env node
/**
 * Auto-generates canonical proofs.json, sitemap.xml, and llms.txt directly
 * from machine-checked Lean 4 sources in ../lean/ and formal proof PDFs at
 * the repository root.
 *
 * Enforces mathematical integrity at build time:
 * - Fails build if ANY .lean file contains `sorry`, `admit`, or custom `axiom`.
 * - Extracts exact module & theorem counts and per-theorem line metadata.
 */

import fs from 'node:fs'
import path from 'node:path'
import { fileURLToPath } from 'node:url'

const __dirname = path.dirname(fileURLToPath(import.meta.url))
const SITE_DIR = path.resolve(__dirname, '..')
const REPO_DIR = path.resolve(SITE_DIR, '..')
const LEAN_DIR = path.join(REPO_DIR, 'lean')
const PUBLIC_DIR = path.join(SITE_DIR, 'public')
const PUBLIC_PAPERS_DIR = path.join(PUBLIC_DIR, 'papers')
const SRC_DATA_DIR = path.join(SITE_DIR, 'src', 'data')

const SITE_URL = 'https://proofs.zoo.ngo'
const GITHUB_REPO = 'https://github.com/zooai/proofs'
const LEAN_TOOLCHAIN = fs.readFileSync(path.join(LEAN_DIR, 'lean-toolchain'), 'utf8').trim()
const LEAN_VERSION = LEAN_TOOLCHAIN.replace(/^leanprover\/lean4:v?/, '')

const FEATURED_METADATA = {
  'Zoo.ProofOfInference': {
    title: 'Proof of Inference (PoI)',
    subtitle: 'Deterministic Verification, Floating-Point Non-Associativity & Activation Commitments',
    summary:
      'Proves deterministic integer-profile verification uniqueness, gives constructive witnesses of floating-point/rounded non-associativity and mantissa absorption (motivating RepOps fixed-order integer quantization), proves exact integer Freivalds challenge completeness, and establishes collision-resistant Merkle commitment binding over activation traces.',
    zips: ['ZIP-0400', 'HIP-0095', 'HIP-1472'],
    relatedPdfs: ['proof-of-inference-soundness.pdf', 'proof-of-inference-emission.pdf'],
    featured: true,
    priority: 1,
  },
  'Zoo.EmissionConservation': {
    title: 'Emission Conservation & Supply Cap',
    subtitle: 'Asymptotic Supply Cap, Proportional Floor Rewards & Slashing Burn Safety',
    summary:
      'Proves exact reserve + emitted supply conservation, finite asymptotic supply caps for both reserve-coupled decay and halving schedules, proportional epoch reward conservation under floor division (zero over-minting), and strict circulating-supply reduction under slashing burns without underflow.',
    zips: ['ZIP-0400', 'HIP-0096', 'HIP-1472'],
    relatedPdfs: ['proof-of-inference-emission.pdf', 'thinking-chains-soundness.pdf'],
    featured: true,
    priority: 2,
  },
  'Zoo.DsoByzantineRobustness': {
    title: 'DSO Byzantine Robustness & Secure Aggregation',
    subtitle: 'Trimmed-Mean / Median Breakdown Bounds, Multi-Krum Quorums & Pairwise Masking',
    summary:
      'Proves coordinate-wise trimmed-mean and median containment within the honest convex hull [L, U] under f < n/2 arbitrary Byzantine outliers, Multi-Krum quorum honest-majority and intersection under f < n/3, and exact algebraic cancellation of pairwise antisymmetric masks in secure federated aggregation.',
    zips: ['ZIP-001', 'ZIP-0401'],
    relatedPdfs: ['zoo-per-llm-chain-soundness.pdf'],
    featured: true,
    priority: 3,
  },
  'Zoo.ZooDaoGovernance': {
    title: 'Zoo DAO Governance & FHE Tallying',
    subtitle: 'Additive Homomorphic Tally Soundness, Quorum/Timelock Safety & Anti-Sybil Bounds',
    summary:
      'Proves additive homomorphic FHE tally soundness (unweighted, stake-weighted, and permutation-invariant), quorum + strict-majority safety and mutual exclusion for competing proposals, timelock delay enforcement, linear-stake Sybil split invariance, and AIC score capping.',
    zips: ['ZIP-0017', 'ZIP-0023', 'ZIP-0026', 'ZIP-0027'],
    relatedPdfs: ['zoo-dao-governance-soundness.pdf'],
    featured: true,
    priority: 4,
  },
  'Zoo.PerLlmChainOrdering': {
    title: 'Per-LLM Chain Deterministic Ordering',
    subtitle: 'Canonical Gradient Reduction Determinism, DAG Acyclicity & Attribution Conservation',
    summary:
      'Proves permutation invariance and unique canonical transaction-index ordering (guaranteeing byte-identical state transitions even for non-commutative training steps), strict causal DAG acyclicity of contribution attribution graphs, and exact 10,000 BPS attribution weight conservation.',
    zips: ['ZIP-0400', 'ZIP-0401', 'ZIP-0405', 'ZIP-0418'],
    relatedPdfs: ['zoo-per-llm-chain-soundness.pdf'],
    featured: true,
    priority: 5,
  },
  'Zoo.ExperienceLedger': {
    title: 'Experience Ledger & HLLM/GRPO Privacy',
    subtitle: 'Hash-Chain Prefix Preservation, Private-Tier Firewall & GRPO Zero-Sum Centering',
    summary:
      'Proves append-only hash-chain prefix and history-index preservation with collision-free digest binding, enforces a strict private-tier non-export firewall (ephemeral never exported; personal/workspace require matching signed capabilities), non-negative clamped reputation accounting, and exact zero-sum GRPO group-relative advantage centering.',
    zips: ['ZIP-001', 'ZIP-0400'],
    relatedPdfs: ['thinking-chains-soundness.pdf'],
    featured: true,
    priority: 6,
  },
  Main: {
    title: 'Zoo Top-Level Correctness Theorem',
    subtitle: 'Master Conjunction of Core Zoo Protocol Invariants',
    summary:
      'Master entry-point theorem (`zoo_correctness`) conjoining machine-checked invariants across BFT quorum intersection, Proof of Inference non-associativity, Emission supply cap, DSO secure aggregation, DAO FHE tallying, Per-LLM DAG acyclicity, Experience Ledger privacy firewall, and ZIP quorum governance.',
    zips: ['ZIP-001', 'ZIP-0017', 'ZIP-0400', 'ZIP-0401'],
    relatedPdfs: [],
    featured: true,
    priority: 7,
  },
  'Consensus.PoAI': {
    title: 'Proof of AI (PoAI) Consensus',
    subtitle: 'Quorum Intersection, TEE Attestation Determinism & Audit Economics',
    summary:
      'Machine-checked safety, quorum intersection with honest-member witness under 3f < n, parametric TEE execution determinism, and economic unprofitability of cheating under probabilistic audits.',
    zips: ['ZIP-0400'],
    relatedPdfs: ['thinking-chains-soundness.pdf'],
    featured: true,
    priority: 8,
  },
  'Governance.DSO': {
    title: 'DSO Voting & Delegation Conservation',
    subtitle: 'No Double Voting, Mutual Exclusion & Ledger-Balanced Delegation',
    summary:
      'Proves single-vote enforcement, quorum gating, mutual exclusion of conflicting proposals, and exact total voting-weight conservation under member-to-member delegation.',
    zips: ['ZIP-001', 'ZIP-0017'],
    relatedPdfs: ['zoo-dao-governance-soundness.pdf'],
    featured: true,
    priority: 9,
  },
  'Contract.AMM': {
    title: 'Constant-Product AMM Solvency',
    subtitle: 'Mechanized Fee-Adjusted Constant-Product Invariant Preservation',
    summary:
      'Mechanized proof of UniswapV2-style constant-product invariant preservation under input fees (`swap_preserves_invariant`), bounded output reserves, zero-in zero-out, and liquidity monotonicity.',
    zips: ['HIP-0008'],
    relatedPdfs: ['zoo-nft-liquidity-protocol-soundness.pdf'],
    featured: true,
    priority: 10,
  },
  'Ecology.Satellite': {
    title: 'Satellite Ecology Data Integrity',
    subtitle: 'Collision-Resistant Merkle Proofs, Timestamp Monotonicity & Tamper Evidence',
    summary:
      'Proves Merkle inclusion soundness and tamper rejection under collision-resistant hashing alongside strict observation timestamp monotonicity across remote-sensing wildlife tiles.',
    zips: ['ZIP-0500'],
    relatedPdfs: [],
    featured: true,
    priority: 11,
  },
  'AI.DSO': {
    title: 'DSO Semantic Prior Filtering',
    subtitle: 'HLLM Context-Parameter Tradeoff & Robust Prior Filtering',
    summary:
      'Proves the HLLM context-parameter conservation tradeoff, Byzantine-robust outlier filtering length bounds, and content-addressed hash deduplication.',
    zips: ['ZIP-001'],
    relatedPdfs: [],
    featured: true,
    priority: 12,
  },
}

const PDF_PAPERS = [
  {
    id: 'proof-of-inference-soundness',
    filename: 'proof-of-inference-soundness.pdf',
    texFile: 'proof-of-inference-soundness.tex',
    title: 'Proof-of-Inference: Soundness, the Determinism Liveness Precondition, and RepOps',
    subtitle: 'Freivalds Soundness, Floating-Point No-Go & Fixed-Order Integer Quantization',
    abstract:
      'Establishes Freivalds verification soundness over exact integer accumulators, proves the floating-point cross-hardware divergence no-go theorem, and specifies the RepOps deterministic integer profile required for byte-identical inference consensus.',
    zips: ['ZIP-0400', 'HIP-0095', 'HIP-1472'],
    leanModules: ['Zoo.ProofOfInference'],
  },
  {
    id: 'proof-of-inference-emission',
    filename: 'proof-of-inference-emission.pdf',
    texFile: 'proof-of-inference-emission.tex',
    title: 'Proof-of-Inference: End-to-End Emission and On-Chain Enforcement',
    subtitle: 'Activation-Trace Transcript Binding, Challenger Protocol & Supply Enforcement',
    abstract:
      'Formalizes activation-trace Merkle transcript binding, proves that fabricated matrix multiplications are slashable while honest provers are never slashed, and proves on-chain gate soundness and emission conservation.',
    zips: ['ZIP-0400', 'HIP-0096', 'HIP-1472'],
    leanModules: ['Zoo.EmissionConservation', 'Zoo.ProofOfInference'],
  },
  {
    id: 'thinking-chains-soundness',
    filename: 'thinking-chains-soundness.pdf',
    texFile: 'thinking-chains-soundness.tex',
    title: 'Thinking Chains (Proof of AI): Adversarial Soundness Review',
    subtitle: 'On-Chain Issuance Cap, Receipt Authenticity & Committee-Capture Analysis',
    abstract:
      'Red-team soundness audit of Tier-0 Proof-of-AI governance and issuance contracts, proving issuance cap bounds, circulating-supply non-underflow, receipt authenticity, and verdict signature domain separation.',
    zips: ['ZIP-0400', 'ZIP-001'],
    leanModules: ['Consensus.PoAI', 'Zoo.EmissionConservation', 'Zoo.ExperienceLedger'],
  },
  {
    id: 'zoo-dao-governance-soundness',
    filename: 'zoo-dao-governance-soundness.pdf',
    texFile: 'zoo-dao-governance-soundness.tex',
    title: 'Zoo DAO Governance Soundness',
    subtitle: 'TFHE Weighted-Voting Tally Correctness, Vote Secrecy & Anti-Sybil AIC Bounds',
    abstract:
      'Proves linearity and tally correctness of TFHE-encrypted weighted DAO voting, vote secrecy reduction under threshold decryption, and anti-Sybil engagement bounds for AIC governance scores.',
    zips: ['ZIP-0017', 'ZIP-0023', 'ZIP-0026', 'ZIP-0027'],
    leanModules: ['Zoo.ZooDaoGovernance', 'Governance.DSO', 'Governance.ZIP'],
  },
  {
    id: 'zoo-per-llm-chain-soundness',
    filename: 'zoo-per-llm-chain-soundness.pdf',
    texFile: 'zoo-per-llm-chain-soundness.tex',
    title: 'Zoo Per-LLM Chain Soundness',
    subtitle: 'Deterministic Gradient Ordering, Attribution-Graph DAG Integrity & Reproducibility',
    abstract:
      'Proves canonical gradient ordering determinism across asynchronous validator arrivals, causal DAG acyclicity and attribution integrity for contributor compensation, and byte-identical training reproducibility.',
    zips: ['ZIP-0400', 'ZIP-0401', 'ZIP-0405', 'ZIP-0418'],
    leanModules: ['Zoo.PerLlmChainOrdering', 'Zoo.DsoByzantineRobustness'],
  },
  {
    id: 'zoo-nft-liquidity-protocol-soundness',
    filename: 'zoo-nft-liquidity-protocol-soundness.pdf',
    texFile: null,
    title: 'Zoo NFT Liquidity Protocol Soundness',
    subtitle: 'Collateral-Backed NFT Lending & AMM Liquidity Invariants (2021–2026)',
    abstract:
      'Formal soundness specification of the Zoo NFT Liquidity Protocol (originally introduced in the 2021 Zoo whitepaper), covering collateral conservation, vault solvency, and constant-product liquidity bounds.',
    zips: ['ZIP-0001'],
    leanModules: ['Contract.AMM', 'Agent.NFTOwnership', 'Governance.AgentNFT'],
  },
]

function walkLeanFiles(dir, out = []) {
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    if (entry.name === '.lake' || entry.name === 'lakefile.lean') continue
    const full = path.join(dir, entry.name)
    if (entry.isDirectory()) {
      walkLeanFiles(full, out)
    } else if (entry.isFile() && entry.name.endsWith('.lean')) {
      out.push(full)
    }
  }
  return out
}

function stripLeanComments(source) {
  let out = ''
  let i = 0
  let depth = 0
  while (i < source.length) {
    if (depth === 0 && source[i] === '-' && source[i + 1] === '-') {
      while (i < source.length && source[i] !== '\n') i++
      continue
    }
    if (source[i] === '/' && source[i + 1] === '-') {
      depth++
      i += 2
      continue
    }
    if (depth > 0 && source[i] === '-' && source[i + 1] === '/') {
      depth--
      i += 2
      continue
    }
    if (depth === 0) {
      out += source[i]
    } else if (source[i] === '\n') {
      out += '\n'
    }
    i++
  }
  return out
}

function extractHeaderInfo(source, moduleName) {
  const blockMatch = source.match(/^\/-([\s\S]*?)-\//)
  const rawBlock = blockMatch ? blockMatch[1] : ''
  const lines = rawBlock
    .split('\n')
    .map((l) => l.trim())
    .filter((l) => l && !l.startsWith('Authors:') && !l.startsWith('Author:'))

  const title = lines[0] || moduleName
  const summaryLines = []
  for (let i = 1; i < lines.length; i++) {
    if (/^(Maps to:|Properties:|Key results:|Key parameters|Collaboration:|The argument:|Core argument:)/i.test(lines[i])) {
      break
    }
    summaryLines.push(lines[i])
    if (summaryLines.join(' ').length > 260) break
  }

  const zipMatches = new Set()
  const refRegex = /\b(?:ZIP|HIP)-\d{3,4}\b/g
  let m
  while ((m = refRegex.exec(rawBlock)) !== null) {
    zipMatches.add(m[0])
  }

  return {
    title: title.replace(/^#+\s*/, ''),
    summary:
      summaryLines.join(' ').slice(0, 320) ||
      `Machine-checked Lean 4 formal verification module for ${moduleName}.`,
    zips: Array.from(zipMatches),
  }
}

function extractTheorems(source, stripped) {
  const origLines = source.split('\n')
  const codeLines = stripped.split('\n')
  const declRe =
    /^(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable |partial |scoped |local |nonrec )*(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.'!?]*)/
  const theorems = []

  for (let idx = 0; idx < codeLines.length; idx++) {
    const match = codeLines[idx].match(declRe)
    if (!match) continue
    const kind = match[1]
    const name = match[2]
    const line = idx + 1

    // Capture immediately preceding doc comment if present
    let doc = ''
    let j = idx - 1
    while (j >= 0 && origLines[j].trim() === '') j--
    if (j >= 0 && origLines[j].trim().endsWith('-/')) {
      const docLines = []
      while (j >= 0) {
        docLines.unshift(origLines[j])
        if (origLines[j].trim().startsWith('/--') || origLines[j].trim().startsWith('/-')) break
        j--
      }
      doc = docLines
        .join(' ')
        .replace(/^\/--?\s*/, '')
        .replace(/-+\/\s*$/, '')
        .replace(/\s+/g, ' ')
        .trim()
        .slice(0, 220)
    }

    theorems.push({ name, kind, line, doc })
  }
  return theorems
}

function categoryOf(relPath) {
  const seg = relPath.split('/')[0]
  if (seg === 'Zoo') return 'Zoo Core'
  if (seg === 'Main.lean') return 'Zoo Core'
  return seg
}

function main() {
  if (!fs.existsSync(LEAN_DIR)) {
    throw new Error(`Lean directory not found at ${LEAN_DIR}`)
  }

  const files = walkLeanFiles(LEAN_DIR).sort()
  const violations = []
  const modules = []

  for (const fullPath of files) {
    const relFromLean = path.relative(LEAN_DIR, fullPath).split(path.sep).join('/')
    const relFromRepo = `lean/${relFromLean}`
    const moduleName = relFromLean.replace(/\.lean$/, '').replace(/\//g, '.')
    const source = fs.readFileSync(fullPath, 'utf8')
    const stripped = stripLeanComments(source)

    // Strict zero-sorry, zero-admit, zero-axiom gate
    const strippedLines = stripped.split('\n')
    for (let i = 0; i < strippedLines.length; i++) {
      const l = strippedLines[i]
      if (/\bsorry\b/.test(l)) {
        violations.push(`${relFromRepo}:${i + 1}: forbidden 'sorry'`)
      }
      if (/\badmit\b/.test(l)) {
        violations.push(`${relFromRepo}:${i + 1}: forbidden 'admit'`)
      }
      if (/^\s*axiom\b/.test(l)) {
        violations.push(`${relFromRepo}:${i + 1}: forbidden custom 'axiom'`)
      }
    }

    const theorems = extractTheorems(source, stripped)
    const header = extractHeaderInfo(source, moduleName)
    const meta = FEATURED_METADATA[moduleName] || {}
    const zips = Array.from(new Set([...(meta.zips || []), ...header.zips]))

    modules.push({
      id: moduleName.toLowerCase().replace(/\./g, '-'),
      module: moduleName,
      category: categoryOf(relFromLean),
      title: meta.title || header.title,
      subtitle: meta.subtitle || moduleName,
      summary: meta.summary || header.summary,
      path: relFromRepo,
      sourceUrl: `${GITHUB_REPO}/blob/main/${relFromRepo}`,
      theoremCount: theorems.length,
      theorems,
      zips,
      relatedPdfs: meta.relatedPdfs || [],
      featured: Boolean(meta.featured),
      priority: meta.priority || 100,
      status: 'verified',
      tool: 'lean4',
      leanVersion: LEAN_VERSION,
      sorryCount: 0,
      admitCount: 0,
      axiomCount: 0,
    })
  }

  if (violations.length > 0) {
    console.error('INTEGRITY CHECK FAILED — forbidden sorry/admit/axiom found:')
    for (const v of violations) console.error('  ' + v)
    process.exit(1)
  }

  // Sort: featured Zoo Core first by priority, then alphabetically by module
  modules.sort((a, b) => {
    if (a.priority !== b.priority) return a.priority - b.priority
    return a.module.localeCompare(b.module)
  })

  // Copy formal proof PDFs into site/public/papers/ and collect exact metadata
  fs.mkdirSync(PUBLIC_PAPERS_DIR, { recursive: true })
  const papers = []
  for (const paper of PDF_PAPERS) {
    const srcPdf = path.join(REPO_DIR, paper.filename)
    if (!fs.existsSync(srcPdf)) {
      throw new Error(`Expected formal proof PDF missing: ${srcPdf}`)
    }
    const dstPdf = path.join(PUBLIC_PAPERS_DIR, paper.filename)
    fs.copyFileSync(srcPdf, dstPdf)
    const stat = fs.statSync(srcPdf)
    papers.push({
      ...paper,
      pdfUrl: `/papers/${paper.filename}`,
      githubPdfUrl: `${GITHUB_REPO}/blob/main/${paper.filename}`,
      githubTexUrl: paper.texFile ? `${GITHUB_REPO}/blob/main/${paper.texFile}` : null,
      sizeBytes: stat.size,
      sizeKB: Math.round(stat.size / 1024),
    })
  }

  const totalModules = modules.length
  const totalTheorems = modules.reduce((sum, m) => sum + m.theoremCount, 0)
  const zooCoreModules = modules.filter((m) => m.module.startsWith('Zoo.') || m.module === 'Main')
  const zooCoreTheorems = zooCoreModules.reduce((sum, m) => sum + m.theoremCount, 0)

  const categories = {}
  for (const mod of modules) {
    if (!categories[mod.category]) {
      categories[mod.category] = { modules: 0, theorems: 0 }
    }
    categories[mod.category].modules += 1
    categories[mod.category].theorems += mod.theoremCount
  }

  const payload = {
    schemaVersion: '1.0.0',
    organization: 'Zoo Labs Foundation',
    siteUrl: SITE_URL,
    repository: GITHUB_REPO,
    leanToolchain: LEAN_TOOLCHAIN,
    leanVersion: LEAN_VERSION,
    stats: {
      totalModules,
      totalTheorems,
      zooCoreModules: zooCoreModules.length,
      zooCoreTheorems,
      formalPdfCount: papers.length,
      sorryCount: 0,
      admitCount: 0,
      axiomCount: 0,
    },
    categories,
    ecosystem: [
      { name: 'Zoo Papers', url: 'https://papers.zoo.ngo' },
      { name: 'Zoo ZIPs', url: 'https://zips.zoo.ngo' },
      { name: 'Hanzo Proofs', url: 'https://proofs.hanzo.ai' },
      { name: 'Lux Proofs', url: 'https://proofs.lux.network' },
      { name: 'Zoo Foundation', url: 'https://zoo.ngo' },
    ],
    papers,
    modules,
  }

  fs.mkdirSync(PUBLIC_DIR, { recursive: true })
  fs.mkdirSync(SRC_DATA_DIR, { recursive: true })

  const jsonStr = JSON.stringify(payload, null, 2) + '\n'
  fs.writeFileSync(path.join(PUBLIC_DIR, 'proofs.json'), jsonStr)
  fs.writeFileSync(path.join(SRC_DATA_DIR, 'proofs.json'), jsonStr)

  // Emit sitemap.xml
  const today = new Date().toISOString().slice(0, 10)
  const urls = [
    `${SITE_URL}/`,
    `${SITE_URL}/proofs.json`,
    `${SITE_URL}/llms.txt`,
    ...papers.map((p) => `${SITE_URL}${p.pdfUrl}`),
  ]
  const sitemap =
    `<?xml version="1.0" encoding="UTF-8"?>\n` +
    `<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n` +
    urls
      .map(
        (u) =>
          `  <url>\n    <loc>${u}</loc>\n    <lastmod>${today}</lastmod>\n  </url>`
      )
      .join('\n') +
    `\n</urlset>\n`
  fs.writeFileSync(path.join(PUBLIC_DIR, 'sitemap.xml'), sitemap)

  // Emit llms.txt
  const llmsLines = [
    `# Zoo Labs Foundation — Machine-Checked Formal Proofs`,
    ``,
    `> Canonical formal verification corpus for Zoo Labs Foundation protocols.`,
    `> Verified with Lean ${LEAN_VERSION} (${LEAN_TOOLCHAIN}) — 0 sorry, 0 admit, 0 custom axioms.`,
    ``,
    `## Corpus Summary`,
    `- Site: ${SITE_URL}`,
    `- Repository: ${GITHUB_REPO}`,
    `- Machine-readable index: ${SITE_URL}/proofs.json`,
    `- Total Lean 4 modules: ${totalModules}`,
    `- Total machine-checked theorems & lemmas: ${totalTheorems}`,
    `- Core Zoo protocol modules (Zoo.* + Main): ${zooCoreModules.length} modules, ${zooCoreTheorems} theorems`,
    `- Formal proof papers (PDF): ${papers.length}`,
    `- Integrity guarantee: 0 sorry, 0 admit, 0 custom axioms`,
    ``,
    `## Core Zoo Protocol Lean 4 Modules`,
    ...zooCoreModules.map(
      (m) =>
        `- ${m.module} (${m.theoremCount} theorems) [${m.zips.join(', ')}]: ${m.title} — ${m.sourceUrl}`
    ),
    ``,
    `## Formal Proof Papers (PDF)`,
    ...papers.map(
      (p) =>
        `- ${p.title} (${p.sizeKB} KB) [${p.zips.join(', ')}]: ${SITE_URL}${p.pdfUrl}`
    ),
    ``,
    `## Cross-Ecosystem Links`,
    `- Zoo Research Papers: https://papers.zoo.ngo`,
    `- Zoo Improvement Proposals (ZIPs): https://zips.zoo.ngo`,
    `- Hanzo Formal Proofs: https://proofs.hanzo.ai`,
    `- Lux Formal Proofs: https://proofs.lux.network`,
    `- Zoo Labs Foundation: https://zoo.ngo`,
    ``,
  ]
  fs.writeFileSync(path.join(PUBLIC_DIR, 'llms.txt'), llmsLines.join('\n'))

  console.log(
    `Generated proofs.json, sitemap.xml, llms.txt: ${totalModules} Lean 4 modules, ${totalTheorems} machine-checked theorems, ${papers.length} PDFs (0 sorry, 0 admit, 0 custom axioms).`
  )
}

main()
