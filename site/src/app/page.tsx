import { Code2, Download, ExternalLink, FileText, ShieldCheck } from 'lucide-react'
import { proposalUrl, siteConfig } from '@/config/proofs'
import { Header } from '@/components/Header'
import { ProofExplorer } from '@/components/ProofExplorer'
import { Footer } from '@/components/Footer'

export default function Home() {
  const { dataset } = siteConfig
  const { stats, modules, categories, papers, leanVersion } = dataset

  return (
    <div className="min-h-svh flex flex-col bg-background text-foreground">
      <Header config={siteConfig} />

      <main className="flex-1">
        {/* Hero */}
        <section className="max-w-7xl mx-auto px-6 pt-16 pb-12">
          <div className="inline-flex items-center gap-2 px-3 py-1 rounded-md border border-border text-xs font-mono text-foreground mb-5">
            <ShieldCheck className="h-3.5 w-3.5" />
            <span>
              Lean {leanVersion} · {stats.sorryCount} sorry · {stats.admitCount} admit · {stats.axiomCount} custom axioms
            </span>
          </div>

          <h1 className="text-4xl md:text-5xl font-bold tracking-tight mb-4">
            {siteConfig.fullName}
            <span className="block text-muted-foreground text-2xl md:text-3xl font-normal mt-1">
              Machine-Checked Formal Proofs
            </span>
          </h1>

          <p className="text-base md:text-lg text-muted-foreground max-w-3xl leading-relaxed mb-8">
            {siteConfig.description}
          </p>

          {/* 4-column symmetric KPI grid */}
          <div className="grid grid-cols-2 lg:grid-cols-4 gap-4 mb-8">
            <div className="rounded-lg border border-border bg-card p-5">
              <p className="text-xs font-mono text-muted-foreground uppercase tracking-wider mb-1">
                Lean 4 Modules
              </p>
              <p className="text-3xl font-mono font-bold text-foreground">
                {stats.totalModules}
              </p>
              <p className="text-xs font-mono text-muted-foreground mt-1">
                lake build exit 0
              </p>
            </div>

            <div className="rounded-lg border border-border bg-card p-5">
              <p className="text-xs font-mono text-muted-foreground uppercase tracking-wider mb-1">
                Verified Theorems
              </p>
              <p className="text-3xl font-mono font-bold text-foreground">
                {stats.totalTheorems}
              </p>
              <p className="text-xs font-mono text-muted-foreground mt-1">
                0 sorry · 0 admit · 0 axioms
              </p>
            </div>

            <div className="rounded-lg border border-border bg-card p-5">
              <p className="text-xs font-mono text-muted-foreground uppercase tracking-wider mb-1">
                Zoo Core Protocols
              </p>
              <p className="text-3xl font-mono font-bold text-foreground">
                {stats.zooCoreModules}
              </p>
              <p className="text-xs font-mono text-muted-foreground mt-1">
                {stats.zooCoreTheorems} core theorems
              </p>
            </div>

            <div className="rounded-lg border border-border bg-card p-5">
              <p className="text-xs font-mono text-muted-foreground uppercase tracking-wider mb-1">
                Formal Proof PDFs
              </p>
              <p className="text-3xl font-mono font-bold text-foreground">
                {stats.formalPdfCount}
              </p>
              <p className="text-xs font-mono text-muted-foreground mt-1">
                LaTeX + Lean 4 cross-linked
              </p>
            </div>
          </div>

          {/* Quick links bar */}
          <div className="flex flex-wrap items-center gap-3 text-xs font-mono">
            <a
              href="/proofs.json"
              className="inline-flex items-center gap-1.5 px-3 py-1.5 rounded-md bg-foreground text-background hover:opacity-85 transition-opacity"
            >
              <Code2 className="h-3.5 w-3.5" />
              proofs.json
            </a>
            <a
              href="/llms.txt"
              className="inline-flex items-center gap-1.5 px-3 py-1.5 rounded-md border border-border text-foreground hover:border-foreground/60 transition-colors"
            >
              <FileText className="h-3.5 w-3.5" />
              llms.txt
            </a>
            <a
              href="https://zips.zoo.ngo"
              target="_blank"
              rel="noopener noreferrer"
              className="inline-flex items-center gap-1.5 px-3 py-1.5 rounded-md border border-border text-muted-foreground hover:text-foreground hover:border-foreground/60 transition-colors"
            >
              zips.zoo.ngo
              <ExternalLink className="h-3 w-3" />
            </a>
            <a
              href="https://papers.zoo.ngo"
              target="_blank"
              rel="noopener noreferrer"
              className="inline-flex items-center gap-1.5 px-3 py-1.5 rounded-md border border-border text-muted-foreground hover:text-foreground hover:border-foreground/60 transition-colors"
            >
              papers.zoo.ngo
              <ExternalLink className="h-3 w-3" />
            </a>
            <a
              href="https://proofs.hanzo.ai"
              target="_blank"
              rel="noopener noreferrer"
              className="inline-flex items-center gap-1.5 px-3 py-1.5 rounded-md border border-border text-muted-foreground hover:text-foreground hover:border-foreground/60 transition-colors"
            >
              proofs.hanzo.ai
              <ExternalLink className="h-3 w-3" />
            </a>
            <a
              href="https://proofs.lux.network"
              target="_blank"
              rel="noopener noreferrer"
              className="inline-flex items-center gap-1.5 px-3 py-1.5 rounded-md border border-border text-muted-foreground hover:text-foreground hover:border-foreground/60 transition-colors"
            >
              proofs.lux.network
              <ExternalLink className="h-3 w-3" />
            </a>
          </div>
        </section>

        {/* Interactive Lean 4 Proof Explorer */}
        <div className="max-w-7xl mx-auto px-6 pb-20">
          <ProofExplorer modules={modules} categories={categories} />
        </div>

        {/* Formal Proof Papers (PDF) */}
        <section
          id="papers"
          aria-label="Formal proof papers"
          className="max-w-7xl mx-auto px-6 pb-12"
        >
          <div className="border-t border-border pt-14 mb-8">
            <p className="text-xs font-mono text-muted-foreground uppercase tracking-wider mb-2">
              {papers.length} Published Formal Proof Papers
            </p>
            <h2 className="text-2xl md:text-3xl font-bold tracking-tight">
              Formal Proof PDFs &amp; LaTeX Specifications
            </h2>
          </div>

          <div className="grid gap-4 md:grid-cols-2 lg:grid-cols-3">
            {papers.map((paper) => (
              <article
                key={paper.id}
                className="flex flex-col rounded-lg border border-border bg-card p-5 hover:border-foreground/50 transition-colors"
              >
                <div className="flex items-center justify-between gap-2 mb-3">
                  <span className="px-2 py-0.5 text-[11px] font-mono border border-border text-foreground rounded">
                    PDF · {paper.sizeKB} KB
                  </span>
                  <FileText className="h-4 w-4 text-muted-foreground" />
                </div>

                <h3 className="text-base font-semibold text-foreground tracking-tight mb-1">
                  {paper.title}
                </h3>

                <p className="text-xs text-muted-foreground mb-3">
                  {paper.subtitle}
                </p>

                <p className="text-sm text-muted-foreground/90 leading-relaxed mb-4 flex-1">
                  {paper.abstract}
                </p>

                <div className="flex flex-wrap gap-1.5 mb-4">
                  {paper.zips.map((code) => (
                    <a
                      key={code}
                      href={proposalUrl(code)}
                      target="_blank"
                      rel="noopener noreferrer"
                      className="inline-flex items-center gap-1 px-2 py-0.5 text-[11px] font-mono border border-border rounded text-foreground hover:bg-foreground hover:text-background transition-colors"
                    >
                      {code}
                      <ExternalLink className="h-2.5 w-2.5" />
                    </a>
                  ))}
                </div>

                <div className="flex items-center gap-2 pt-3 border-t border-border">
                  <a
                    href={paper.pdfUrl}
                    target="_blank"
                    rel="noopener noreferrer"
                    className="flex-1 inline-flex items-center justify-center gap-1.5 px-3 py-1.5 text-xs font-mono font-medium bg-foreground text-background rounded hover:opacity-85 transition-opacity"
                  >
                    <Download className="h-3.5 w-3.5" />
                    Download PDF
                  </a>
                  {paper.githubTexUrl && (
                    <a
                      href={paper.githubTexUrl}
                      target="_blank"
                      rel="noopener noreferrer"
                      className="px-3 py-1.5 text-xs font-mono border border-border rounded text-muted-foreground hover:text-foreground hover:border-foreground/60 transition-colors"
                    >
                      LaTeX
                    </a>
                  )}
                </div>
              </article>
            ))}
          </div>
        </section>
      </main>

      <Footer config={siteConfig} />
    </div>
  )
}
