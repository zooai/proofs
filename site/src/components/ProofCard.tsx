'use client'

import { useState } from 'react'
import { ChevronDown, ChevronUp, Code2, ExternalLink, FileText, ShieldCheck } from 'lucide-react'
import { proposalUrl, type ProofModule } from '@/config/proofs'

interface ProofCardProps {
  proof: ProofModule
}

export function ProofCard({ proof }: ProofCardProps) {
  const [expanded, setExpanded] = useState(false)

  return (
    <article className="flex flex-col rounded-lg border border-border bg-card transition-colors hover:border-foreground/50">
      <div className="p-5 flex-1 flex flex-col">
        <div className="flex items-center justify-between gap-2 mb-3">
          <div className="flex flex-wrap items-center gap-1.5">
            <span className="px-2 py-0.5 text-[11px] font-mono border border-border text-foreground rounded">
              Lean {proof.leanVersion}
            </span>
            <span className="px-2 py-0.5 text-[11px] font-mono bg-foreground text-background rounded">
              Verified · 0 sorry
            </span>
            <span className="px-2 py-0.5 text-[11px] font-mono bg-secondary text-muted-foreground rounded">
              {proof.category}
            </span>
          </div>
          <ShieldCheck className="h-4 w-4 text-foreground shrink-0" aria-hidden="true" />
        </div>

        <h2 className="text-base font-semibold text-foreground tracking-tight mb-0.5">
          {proof.title}
        </h2>

        <p className="text-xs font-mono text-muted-foreground mb-3">
          {proof.module}
        </p>

        <p className="text-sm text-muted-foreground leading-relaxed mb-4 flex-1">
          {proof.summary}
        </p>

        {proof.zips.length > 0 && (
          <div className="flex flex-wrap gap-1.5 mb-4">
            {proof.zips.map((code) => (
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
        )}

        <div className="pt-3 border-t border-border space-y-3">
          <div className="flex items-center justify-between gap-2">
            <button
              type="button"
              onClick={() => setExpanded((prev) => !prev)}
              className="inline-flex items-center gap-1.5 text-xs font-mono text-foreground hover:underline cursor-pointer"
              aria-expanded={expanded}
            >
              {expanded ? (
                <ChevronUp className="h-3.5 w-3.5" />
              ) : (
                <ChevronDown className="h-3.5 w-3.5" />
              )}
              {expanded ? 'Hide' : 'Inspect'} {proof.theoremCount}{' '}
              {proof.theoremCount === 1 ? 'theorem' : 'theorems'}
            </button>

            <div className="flex items-center gap-2">
              {proof.relatedPdfs.length > 0 && (
                <a
                  href={`/papers/${proof.relatedPdfs[0]}`}
                  target="_blank"
                  rel="noopener noreferrer"
                  className="inline-flex items-center gap-1 px-2.5 py-1 text-xs font-mono border border-border rounded text-muted-foreground hover:text-foreground hover:border-foreground/50 transition-colors"
                >
                  <FileText className="h-3 w-3" />
                  PDF
                </a>
              )}
              <a
                href={proof.sourceUrl}
                target="_blank"
                rel="noopener noreferrer"
                className="inline-flex items-center gap-1.5 px-3 py-1 text-xs font-mono font-medium bg-foreground text-background rounded hover:opacity-85 transition-opacity"
              >
                <Code2 className="h-3.5 w-3.5" />
                Source
              </a>
            </div>
          </div>

          {expanded && proof.theorems.length > 0 && (
            <div className="pt-2 border-t border-border/60 max-h-72 overflow-y-auto space-y-2 pr-1">
              {proof.theorems.map((thm) => (
                <a
                  key={`${thm.name}-${thm.line}`}
                  href={`${proof.sourceUrl}#L${thm.line}`}
                  target="_blank"
                  rel="noopener noreferrer"
                  className="block p-2 rounded border border-border/60 bg-background hover:border-foreground/60 transition-colors"
                >
                  <div className="flex items-center justify-between gap-2">
                    <span className="text-xs font-mono font-medium text-foreground break-all">
                      {thm.kind} {thm.name}
                    </span>
                    <span className="text-[10px] font-mono text-muted-foreground shrink-0">
                      L{thm.line}
                    </span>
                  </div>
                  {thm.doc && (
                    <p className="mt-1 text-[11px] text-muted-foreground line-clamp-2 leading-snug">
                      {thm.doc}
                    </p>
                  )}
                </a>
              ))}
            </div>
          )}
        </div>
      </div>
    </article>
  )
}
