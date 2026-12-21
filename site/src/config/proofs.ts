import proofsData from '@/data/proofs.json'

export interface TheoremEntry {
  name: string
  kind: 'theorem' | 'lemma' | string
  line: number
  doc: string
}

export interface ProofModule {
  id: string
  module: string
  category: string
  title: string
  subtitle: string
  summary: string
  path: string
  sourceUrl: string
  theoremCount: number
  theorems: TheoremEntry[]
  zips: string[]
  relatedPdfs: string[]
  featured: boolean
  priority: number
  status: string
  tool: string
  leanVersion: string
  sorryCount: number
  admitCount: number
  axiomCount: number
}

export interface FormalPaper {
  id: string
  filename: string
  texFile: string | null
  title: string
  subtitle: string
  abstract: string
  zips: string[]
  leanModules: string[]
  pdfUrl: string
  githubPdfUrl: string
  githubTexUrl: string | null
  sizeBytes: number
  sizeKB: number
}

export interface EcosystemLink {
  name: string
  url: string
}

export interface ProofsDataset {
  schemaVersion: string
  organization: string
  siteUrl: string
  repository: string
  leanToolchain: string
  leanVersion: string
  stats: {
    totalModules: number
    totalTheorems: number
    zooCoreModules: number
    zooCoreTheorems: number
    formalPdfCount: number
    sorryCount: number
    admitCount: number
    axiomCount: number
  }
  categories: Record<string, { modules: number; theorems: number }>
  ecosystem: EcosystemLink[]
  papers: FormalPaper[]
  modules: ProofModule[]
}

export interface SiteConfig {
  name: string
  fullName: string
  description: string
  website: string
  github: string
  repoUrl: string
  dataset: ProofsDataset
}

const dataset = proofsData as ProofsDataset

export const siteConfig: SiteConfig = {
  name: 'Zoo Labs',
  fullName: 'Zoo Labs Foundation',
  description: `Machine-checked Lean ${dataset.leanVersion} formal verification corpus for Proof of Inference, emission conservation, DSO Byzantine robustness, FHE-tallied DAO governance, per-LLM training chains, and HLLM/GRPO semantic memory integrity.`,
  website: 'https://zoo.ngo',
  github: 'https://github.com/zooai',
  repoUrl: dataset.repository,
  dataset,
}

export function proposalUrl(code: string): string {
  if (code.startsWith('HIP-')) {
    return 'https://hips.hanzo.ai'
  }
  return 'https://zips.zoo.ngo'
}
